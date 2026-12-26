# /// script
# requires-python = ">=3.11"
# dependencies = ["cryptography>=46"]
# ///
import unittest
import licence as L


class LicenceTests(unittest.TestCase):
    def setUp(self):
        self.data = L.claims(42, 22000, 123456)
        self.key = L.Ed25519PrivateKey.generate()
        self.token = L.issue(self.key, self.data)
        self.pub = self.key.public_key()

    def test_claims(self):
        for fields in [(1, 0, 1), (2**16 - 1, 2**32 - 1, 2**64 - 1)]:
            data = L.claims(*fields)
            self.assertEqual(L.HEADER.unpack(data), (1, *fields))
        for i, bits in enumerate((16, 32, 64)):
            for bad in (True, False, 1.0, -1, 2**bits):
                fields = [1, 0, 1]
                fields[i] = bad
                with self.subTest(field=i, bad=bad):
                    with self.assertRaises(ValueError):
                        L.claims(*fields)
        for fields in [(0, 0, 1), (1, 0, 0)]:
            with self.assertRaises(ValueError):
                L.claims(*fields)

    def test_policy(self):
        for text in [self.token.lower(), self.token.replace("-", "")]:
            self.assertEqual(L.verify(self.pub, text, 42, 22000), 123456)
        for product, day in [(41, 22000), (42, 22001)]:
            with self.assertRaises(ValueError):
                L.verify(self.pub, self.token, product, day)

    def test_binding(self):
        raw = L.decode(self.token, 79)
        for i in range(len(raw)):
            changed = bytearray(raw)
            changed[i] ^= 1
            with self.assertRaises(L.InvalidSignature):
                L.verify(self.pub, L.encode(changed), 42, 21000)
        with self.assertRaises(L.InvalidSignature):
            L.verify(L.Ed25519PrivateKey.generate().public_key(),
                     self.token, 42, 21000)

    def test_lab(self):
        self.assertEqual(L.C.times(29, L.G), L.ZERO)
        for k in range(1, 29):
            Y = L.C.times(k, L.G)
            self.assertEqual(L.unpack(L.pack(Y)), Y)
            lab = L.lab_issue(k, self.data)
            self.assertEqual(L.lab_verify(Y, lab, 42, 21000), 123456)
            with self.assertRaises(ValueError):
                L.verify(self.pub, lab, 42, 21000)

    def test_format(self):
        for bad in ["", "0", self.token + "=", self.token[1:], "-" + self.token]:
            with self.assertRaises(ValueError):
                L.verify(self.pub, bad, 42, 21000)


if __name__ == "__main__":
    unittest.main()
