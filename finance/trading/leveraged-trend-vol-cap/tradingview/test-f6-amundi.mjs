// Offline PineTS regression test. See f6-amundi.md for the isolated test command.
// The synthetic chart and feeds share a bar grid. This exercises the cutoff logic,
// not TradingView's proprietary cross-exchange bar mapping.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { PineTS } from "pinets";

const pine = readFileSync(new URL("./f6-amundi.pine", import.meta.url), "utf8");
assert.ok(pine.includes('indicator("Amundi Nasdaq 2× · Trend & Vol",'));
assert.ok(!pine.includes("shorttitle="));
const day = 86400000;
const bars = Array.from({ length: 510 }, (_, i) => {
    const start = Date.UTC(2024, 0, 1) + day * (i + (i >= 360 ? 6 : 0));
    return {
        openTime: start + 14 * 3600000,
        closeTime: start + (i === 240 ? 18 : 21) * 3600000,
        QLD: 100 + 12 * Math.sin(i / 16),
        QQQ: 100 + (i % 90 < 60 ? 1 : 4) * Math.sin(i * 1.4),
        LQQ: 5 + i / 40,
    };
});
// Sideways prices around SMA 200. A dip can keep an existing position but
// the same price cannot initiate a new one. A red day overrides the buffer.
for (let i = 0; i < 215; i++) {
    bars[i].QLD = 100;
    bars[i].QQQ = 100;
}
[99.8, 101, 99.8, 99.7, 99, 99.8, 101, 99.8].forEach((price, i) => bars[199 + i].QLD = price);
bars[206].QQQ = 112;
const provider = {
    async getSymbolInfo(id) {
        const [prefix, ticker] = id.split(":");
        return { tickerid: id, prefix, ticker, timezone: "America/New_York", type: "fund", mintick: 0.01 };
    },
    async getMarketData(id) {
        const key = id.split(":").pop();
        return bars.map(({ openTime, closeTime, ...quotes }, i) => {
            const close = quotes[key];
            if (i === 310 && key === "QLD") closeTime -= 3600000;
            return { openTime, closeTime, close, open: close, high: close + 1, low: close - 1, volume: 100 };
        });
    },
};

const mean = xs => xs.reduce((a, b) => a + b, 0) / xs.length;
for (const buffered of [true, false]) {
    const script = buffered ? pine : pine.replace("useBuffer = input.bool(true", "useBuffer = input.bool(false");
    for (const host of ["NASDAQ:QQQ", "EURONEXT:LQQ"]) {
        const { plots } = await new PineTS(provider, host, "D", bars.length).run(script);
        const lag = host === "NASDAQ:QQQ" ? 0 : 1;
        let previous;
        const cases = new Set();
        for (let i = 0; i < bars.length; i++) {
            const j = i - lag;
            const read = name => plots[name].data[i].value;
            const weight = read("Amundi target weight (%)");
            const buy = Boolean(read("Switch to Amundi"));
            const sell = Boolean(read("Switch to cash"));
            const line = read("QLD SMA 200 (projected)");
            assert.ok(!Number.isFinite(read("QLD trend buffer (projected)")));
            if (j < 199 || j === 310 || (lag && i === 360)) {
                assert.ok(!Number.isFinite(line) && !Number.isFinite(weight) && !buy && !sell, host + " invalid input at " + i);
                continue;
            }
            const sma = n => mean(bars.slice(j + 1 - n, j + 1).map(bar => bar.QLD));
            const returns = bars.slice(j - 19, j + 1).map((b, k) => b.QQQ / bars[j - 20 + k].QQQ - 1);
            const avg = mean(returns);
            const vol = Math.sqrt(252 * returns.reduce((s, r) => s + (r - avg) ** 2, 0) / 19);
            const price = bars[j].QLD;
            if (lag) {
                assert.ok(Math.abs(bars[i].LQQ / line - price / sma(200)) < 1e-8);
            } else {
                assert.ok(!Number.isFinite(line));
            }
            const core = price > sma(200) && vol < 0.35;
            const recovery = price > sma(20) && price > sma(50) && vol < 0.28;
            cases.add(core ? "core" : recovery ? "recovery" : "cash");
            assert.ok(Math.abs(read("QQQ realized volatility (%)") - vol * 100) < 1e-5);
            assert.equal(read("QLD adjusted close (USD)"), price);
            for (const n of [20, 50, 200]) assert.ok(Math.abs(read("QLD SMA " + n + " (USD)") - sma(n)) < 1e-6);
            const holding = buffered && previous === 100 &&
                ((price > .995 * sma(200) && vol < .35) ||
                 (price > .995 * Math.max(sma(20), sma(50)) && vol < .28));
            assert.equal(weight, core || recovery || holding ? 100 : 0, host + " on " + j);
            assert.equal(read("Held by SMA buffer"), holding && !core && !recovery ? 1 : 0);
            assert.equal(buy, previous === 0 && weight === 100);
            assert.equal(sell, previous === 100 && weight === 0);
            previous = weight;
        }
        assert.equal(cases.size, 3);
        const weights = plots["Amundi target weight (%)"].data.map(point => point.value);
        assert.deepEqual(weights.slice(199 + lag, 207 + lag), buffered ?
            [0, 100, 100, 100, 0, 0, 100, 0] : [0, 100, 0, 0, 0, 0, 100, 0]);
        console.log(host, buffered ? "buffered" : "original", "passed source, window, cutoff, data gap and transition checks");
    }
}

// The US entry at index 200 happened when Europe could not display it.
// On the next visible bar, index 201 is inside the band and needs that state.
const holiday = {
    ...provider,
    async getMarketData(id) {
        const feed = await provider.getMarketData(id);
        return id.endsWith("LQQ") ? feed.filter((_, i) => i !== 201) : feed;
    },
};
const simulation = await new PineTS(holiday, "EURONEXT:LQQ", "D", bars.length).run(pine);
assert.equal(simulation.plots["Held by SMA buffer"].data[201].value, 1);
assert.equal(simulation.plots["Amundi target weight (%)"].data[201].value, 100);
console.log("Passed US state replay across a missing European bar");

// Use the same price series on the second Amundi listing. Overlay toggles
// must leave every target unchanged, including days with invalid US data.
const xetra = {
    ...provider,
    async getMarketData(id) {
        return provider.getMarketData(id.endsWith("L8I7") ? "LQQ" : id);
    },
};
const drawFloor = pine.replace("showFloor = input.bool(false", "showFloor = input.bool(true");
const hideLine = drawFloor.replace("showSma = input.bool(true", "showSma = input.bool(false");
for (const buffered of [true, false]) {
    const run = script => new PineTS(xetra, "XETR:L8I7", "D", bars.length).run(
        buffered ? script : script.replace("useBuffer = input.bool(true", "useBuffer = input.bool(false"));
    const visible = (await run(drawFloor)).plots;
    const hidden = (await run(hideLine)).plots;
    const values = (plots, name) => plots[name].data.map(point => point.value);
    for (const name of ["Amundi target weight (%)", "Switch to Amundi", "Switch to cash"]) {
        assert.deepEqual(values(visible, name), values(hidden, name));
    }
    const line = "QLD SMA 200 (projected)";
    const floor = "QLD trend buffer (projected)";
    for (const name of [line, floor]) assert.ok(values(hidden, name).every(v => !Number.isFinite(v)));
    assert.ok(Number.isFinite(values(visible, line)[250]));
    const levels = values(visible, floor);
    values(visible, line).forEach((value, i) => {
        if (buffered && Number.isFinite(value)) assert.ok(Math.abs(levels[i] - .995 * value) < 1e-8);
        else assert.ok(!Number.isFinite(levels[i]));
    });
}
console.log("Passed projected QLD gap, optional floor and display-only checks");
