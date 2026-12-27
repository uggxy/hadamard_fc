import HadamardFc.HadUnique
import HadamardFc.OpStability

/-!
# `Main.lean` — headline theorems and their axiom audits

A single entry point that restates (via `#check`) each headline result of the formalization and audits
its axiom dependencies (via `#print axioms`). Every result depends on **only** Lean/Mathlib's three
standard axioms — `propext`, `Classical.choice`, `Quot.sound` — and no `sorry` or user `axiom` anywhere.

Headline results, in order:
* `exists_unique_solClass` — existence & uniqueness of the BVP solution in `SolClass` (the main result);
* `exists_unique_solution` — existence (fixed-point uniqueness form);
* `lemma31_mpr_ac`, `lemma31_mp` — Lemma 3.1, both directions;
* `fixedPoint_boundary` — the multi-point boundary conditions hold at the fixed point;
* `ulamHyers_exists` — the `∃!`-solution form of Ulam–Hyers stability (Def. 2.9);
* `ulamHyers`, `generalizedUlamHyers`, `ulamHyersRassias`, `generalizedUlamHyersRassias` — the four
  Ulam–Hyers-type stability theorems.

To see the restatements and axiom audits printed, run this file directly:
`lake env lean HadamardFc/Main.lean`.
-/

namespace HadamardFc

/-! ## Main theorem: existence & uniqueness in `SolClass` -/

#check @BVPData.exists_unique_solClass
#print axioms BVPData.exists_unique_solClass

/-! ## Existence (Banach fixed-point form) -/

#check @BVPData.exists_unique_solution
#print axioms BVPData.exists_unique_solution

/-! ## Lemma 3.1, both directions -/

#check @BVPData.lemma31_mpr_ac
#print axioms BVPData.lemma31_mpr_ac

#check @BVPData.lemma31_mp
#print axioms BVPData.lemma31_mp

/-! ## Boundary conditions at the fixed point -/

#check @BVPData.fixedPoint_boundary
#print axioms BVPData.fixedPoint_boundary

/-! ## Ulam–Hyers stability, `∃!`-solution form (Def. 2.9) -/

#check @BVPData.ulamHyers_exists
#print axioms BVPData.ulamHyers_exists

/-! ## The four Ulam–Hyers-type stability theorems -/

#check @BVPData.ulamHyers
#print axioms BVPData.ulamHyers

#check @BVPData.generalizedUlamHyers
#print axioms BVPData.generalizedUlamHyers

#check @BVPData.ulamHyersRassias
#print axioms BVPData.ulamHyersRassias

#check @BVPData.generalizedUlamHyersRassias
#print axioms BVPData.generalizedUlamHyersRassias

end HadamardFc
