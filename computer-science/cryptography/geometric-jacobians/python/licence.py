# /// script
# requires-python = ">=3.11"
# dependencies = ["cryptography>=46"]
# ///
"""Offline licence demonstration. No persistent signing keys. CC-BY-4.0."""
import argparse
import base64
import hashlib
import re
import secrets
import time
from struct import Struct

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey, Ed25519PublicKey)
from jacobian import Curve, ZERO

HEADER = Struct(">BHIQ")
LAB = b"Hense/lab-J29/v1\0"
SIGNED = b"Hense/licence-Ed25519/v1\0"
C = Curve(3, (1, 2, 0, 0, 0, 1))
G = ((0, 1), (1,))
ORDER = 29


def pack(P):
    u, v = C.check(P)
    return bytes([len(u)-1, *(u[:-1] + (0, 0))[:2], *(v + (0, 0))[:2]])


def unpack(data):
    n, a, b, c, d = data
    if n not in (1, 2):
        raise ValueError("invalid point length")
    P = C.check(((a, b)[:n] + (1,), C.poly([c, d])))
    if pack(P) != data:
        raise ValueError("noncanonical point")
    return P


def encode(data):
    raw = base64.b32encode(data).decode("ascii").rstrip("=")
    return "-".join(raw[i:i+5] for i in range(0, len(raw), 5))


def decode(code, size):
    length = (8 * size + 4) // 5
    if (len(code) > length + (length-1)//5 or
            not re.fullmatch("[a-zA-Z2-7-]+", code)):
        raise ValueError("bad alphabet or length")
    word = code.upper().replace("-", "")
    if len(word) != length:
        raise ValueError("wrong size")
    raw = base64.b32decode(word + "=" * (-length % 8))
    canonical = encode(raw)
    if (code.upper() not in (word, canonical)
            or canonical.replace("-", "") != word):
        raise ValueError("noncanonical text")
    return raw


def claims(product, expiry, serial):
    if type(product) is not int or not 1 <= product < 2**16:
        raise ValueError("invalid product")
    if type(expiry) is not int or not 0 <= expiry < 2**32:
        raise ValueError("invalid expiry")
    if type(serial) is not int or not 1 <= serial < 2**64:
        raise ValueError("invalid serial")
    return HEADER.pack(1, product, expiry, serial)


def policy(data, product, today):
    version, sku, last, serial = HEADER.unpack(data)
    if (version != 1 or not sku or sku != product or not serial
            or not 0 <= today <= last):
        raise ValueError("policy rejected")
    return serial


def issue(private, data):
    return encode(data + private.sign(SIGNED + data))


def verify(public, code, product, today):
    raw = decode(code, HEADER.size + 64)
    data = raw[:HEADER.size]
    public.verify(raw[HEADER.size:], SIGNED + data)
    return policy(data, product, today)


def challenge(R, Y, data):
    h = hashlib.sha256(LAB + pack(R) + pack(Y) + data)
    return int.from_bytes(h.digest(), "big") % ORDER


def lab_issue(secret, data):
    """Teaching example only. Never use as a licence authority."""
    if not 1 <= secret < ORDER:
        raise ValueError("invalid lab scalar")
    nonce = secrets.randbelow(ORDER - 1) + 1
    R, Y = C.times(nonce, G), C.times(secret, G)
    s = (nonce + challenge(R, Y, data) * secret) % ORDER
    return encode(data + pack(R) + bytes([s]))


def lab_verify(Y, code, product, today):
    raw = decode(code, HEADER.size + 6)
    data, R, s = raw[:-6], unpack(raw[-6:-1]), raw[-1]
    if s >= ORDER or C.check(Y) == ZERO:
        raise ValueError("invalid lab input")
    e = challenge(R, Y, data)
    if C.times(s, G) != C.add(R, C.times(e, Y)):
        raise ValueError("lab equation failed")
    return policy(data, product, today)


def demo(interactive=False, lab_enter=False):
    data = claims(42, 22000, 123456)
    key = Ed25519PrivateKey.generate()
    public = key.public_key()
    ticket = issue(key, data)
    del key
    print("Ed25519 public key (hex)", public.public_bytes_raw().hex())
    print("Offline ticket", ticket)
    print("Serial", verify(public, ticket, 42, 21000))
    x = secrets.randbelow(ORDER - 1) + 1
    Y = C.times(x, G)
    example = lab_issue(x, data)
    print("Lab only", example)
    print("Lab serial", lab_verify(Y, example, 42, 21000))
    if lab_enter:
        word = input("Enter this session's lab ticket: ")
        print("Lab serial", lab_verify(Y, word, 42, 21000))
    if interactive:
        word = input("Enter the Ed25519 ticket for this session: ")
        print("Serial", verify(public, word, 42, 21000))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lab-enter", action="store_true")
    parser.add_argument("--enter", action="store_true")
    parser.add_argument("--public-hex")
    parser.add_argument("--product", type=int, default=42)
    parser.add_argument("--day", type=int, default=int(time.time() // 86400),
                        help="UTC day since 1970-01-01")
    args = parser.parse_args()
    try:
        if args.public_hex is not None:
            key = Ed25519PublicKey.from_public_bytes(
                bytes.fromhex(args.public_hex))
            print("Serial", verify(
                key, input("Ticket: "), args.product, args.day))
        else:
            demo(args.enter, args.lab_enter)
    except (ValueError, InvalidSignature):
        raise SystemExit("Rejected")
