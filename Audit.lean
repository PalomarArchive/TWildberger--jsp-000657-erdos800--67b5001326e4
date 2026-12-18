module

public import Solution

/-!
# Axiom Audit for `JSP-000657` (Erdős Problem #800)

Verifies that all four exported challenge theorems depend exclusively on Lean's three standard
propositional/classical/quotient axioms (`[propext, Classical.choice, Quot.sound]`), with zero
`Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`) or custom axioms.
-/

#print axioms Erdos800Challenge.erdos_800
#print axioms Erdos800Challenge.alon_1994_explicit
#print axioms Erdos800Challenge.diagonalGraphRamsey_eq_multicolourRamsey_two
#print axioms Erdos800Challenge.erdos_800_multicolour_two
