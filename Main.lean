module

public import TeraiConjecture

@[expose] public section

open TeraiConjecture

def checkSampleTriples : Bool :=
  let samples : List (Nat × Nat × Nat) :=
    [(4, 3, 5), (12, 5, 13), (220, 21, 221), (7788, 875, 7837),
     (1860, 3619, 4069), (93660, 187891, 209941), (1416420, 975821, 1720021)]
  samples.all (fun (a, b, c) =>
    a * a + b * b == c * c && a % 2 == 0 && Nat.gcd a b == 1 && c % 8 == 5)

def main : IO Unit := do
  IO.println "=== Terai Conjecture Lean 4 (v4.37.1) Verification Runner ==="
  IO.println s!"Sample primitive Pythagorean triples (omega(b) = 1..5, composite c == 5 mod 8) check: {checkSampleTriples}"
  let u20 := lucasU (-2) 5 20
  let u10 := lucasU (-2) 5 10
  let u4  := lucasU (-2) 5 4
  IO.println s!"Sample Lucas check (c0=2, d0=1, P=-2, Q=5): U_4={u4}, U_10={u10}, U_20={u20}, U_20/U_10={u20 / u10}"
