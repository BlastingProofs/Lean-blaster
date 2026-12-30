"""Check the decimal definition, its references and the real returned integer."""
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class SharedNumerals(unittest.TestCase):
    def test_big_integer_models(self):
        claims = [
            ("Int", "2 ^ 1024", "2 ^ 1024", 2**1024, 2**1024),
            ("Int", "-(2 ^ 1024)", "-(2 ^ 1024)", -(2**1024), -(2**1024)),
            ("Nat", "2 ^ 1024", "2 ^ 1024", 2**1024, 2**1024),
            ("Int", "2 ^ 1100", "2 ^ 1100 + 1", 2**1100, 2**1100 + 1),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Numerals.lean"
            code = ["import Blaster", "set_option Elab.async false"]
            proofs = []
            for i, (sort, lo, hi, low, high) in enumerate(claims):
                formula = f"∀ x : {sort}, x < {lo} ∨ {hi} < x"
                # Separate sessions make the order of diagnostics irrelevant.
                prefix = "#blaster (solve-result: 1) (dump-smt-lib: 1)"
                file.write_text("\n".join(code + [f"{prefix} [{formula}]"]) + "\n")
                output = self.lean(file)
                definitions = re.findall(r"^\(define-fun (\$num\d+) \(\) Int (.+)\)$",
                                         output, re.MULTILINE)
                self.assertEqual(len(definitions), len({low, high}), output)
                self.assertEqual({self.integer(x) for _, x in definitions}, {low, high})
                assertions = " ".join(line for line in output.splitlines()
                                      if line.startswith("(assert"))
                for name, _ in definitions:
                    self.assertIn(name, assertions)
                values = re.findall(r"^ - x: (.+)$", output, re.MULTILINE)
                self.assertEqual(len(values), 1, output)
                x = self.integer(values[0])
                self.assertTrue(low <= x <= high)
                proofs.append(f"example : ¬ ({formula}) := fun h => "
                              f"(by decide +kernel : ¬ (({x} : {sort}) < {lo} ∨ "
                              f"{hi} < ({x} : {sort}))) (h ({x}))")
            file.write_text("\n".join(proofs) + "\n")
            self.lean(file)
    def integer(self, s):
        if s.isascii() and s.isdigit():
            return int(s)
        match = re.fullmatch(r"\(- (\d+)\)", s)
        self.assertIsNotNone(match)
        return -int(match[1])

    def lean(self, file):
        p = subprocess.run(["lake", "lean", str(file)], cwd=ROOT, timeout=90,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(p.returncode, 0, p.stdout)
        return p.stdout


if __name__ == "__main__":
    unittest.main()
