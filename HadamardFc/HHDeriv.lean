import HadamardFc.OpDef
import HadamardFc.HadSemigroup

/-!
# Hilfer–Hadamard derivative and the differential boundary-value problem (Phase 5)

The Hilfer–Hadamard sequential fractional derivative, built from the Euler operator `δ = t d/dt`
and the Hadamard integral, following Definition 2.4 of the paper (case `n = 2`, base point `1`):

* `eulerδ`  — the Euler/Hadamard operator `δ f = t · f'`.
* `hhD2 α β` — `ᴴD^{α,β}` for `α ∈ (1,2]` (so `n = 2`): `ᴴI^{β(2-α)} δ² ᴴI^{(2-α)(1-β)}`.
* `hhD1 α β` — `ᴴD^{α-1,β}` for `α-1 ∈ (0,1]` (so `n = 1`): `ᴴI^{β(2-α)} δ ᴴI^{(2-α)(1-β)}`.
  (Both share the Hadamard orders because `1 - (α-1) = 2 - α`.)
* `seqD α β k` — the sequential operator `ᴴD^{α,β} + k · ᴴD^{α-1,β}` appearing in (1.1); it factors
  as `ᴴI^{β(2-α)} (δ² + k δ) ᴴI^{(2-α)(1-β)}`.

`BVPData.SolvesBVP h₁ h₂ u v` encodes that `(u,v)` solves the differential system (3.1) with forcing
`(h₁,h₂)` together with the multi-point RL integral boundary conditions (1.2).

Lemma 3.1 (its RHS (3.2)/(3.3) is exactly `Φ₁`/`Φ₂`) and the inversion `ᴴD^{α,β} ᴴI^α h = h` are the
remaining Phase-5 targets; see `BLUEPRINT.md`.
-/

namespace HadamardFc

open scoped Real BigOperators

/-- The Euler (Hadamard) operator `δ = t · d/dt`. -/
noncomputable def eulerδ (f : ℝ → ℝ) : ℝ → ℝ := fun t => t * deriv f t

/-- The Hilfer–Hadamard derivative `ᴴD^{α,β}` for `α ∈ (1,2]` (`n = 2`), base point `1`:
`ᴴI^{β(2-α)} δ² ᴴI^{(2-α)(1-β)}`. -/
noncomputable def hhD2 (α β : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  hadInt (β * (2 - α)) (eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) f)))

/-- The Hilfer–Hadamard derivative `ᴴD^{α-1,β}` for `α-1 ∈ (0,1]` (`n = 1`), base point `1`:
`ᴴI^{β(2-α)} δ ᴴI^{(2-α)(1-β)}`. -/
noncomputable def hhD1 (α β : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  hadInt (β * (2 - α)) (eulerδ (hadInt ((2 - α) * (1 - β)) f))

/-- The sequential Hilfer–Hadamard operator `ᴴD^{α,β} + k · ᴴD^{α-1,β}` of problem (1.1). -/
noncomputable def seqD (α β k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t => hhD2 α β f t + k * hhD1 α β f t

/-- Regularity class for a component of a Hilfer–Hadamard solution (the `⟹` direction of Lemma 3.1).
Writing `w = ᴴI^{(2-α)(1-β)}u = ᴴI^{2-γ}u`, a genuine solution has `w ∈ C¹` up to and including the
endpoints, but only `w ∈ C²` on `Ioc 1 e` — never `C²` at `t = 1`, where the forcing part of `w`
carries a `(log t)^{-κ}` term (`κ = β(2-α) ∈ (0,1)`) that is not even `C¹`. This is the sharp class
and matches the paper's `AC²_δ`; demanding `C²` on the closed interval would exclude real solutions
and make non-vacuity fail. -/
def HilferReg (α β : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (hadInt ((2 - α) * (1 - β)) u) (Set.Icc 1 (Real.exp 1)) ∧
  ContDiffOn ℝ 2 (hadInt ((2 - α) * (1 - β)) u) (Set.Ioc 1 (Real.exp 1))

namespace BVPData

variable (P : BVPData)

/-- `(u,v)` solves the sequential Hilfer–Hadamard differential system (3.1) with forcing `(h₁,h₂)`,
subject to the multi-point Riemann–Liouville integral boundary conditions (1.2).

The differential equations are required only on the **open** interval `Ioo 1 e`: at `t = 1` a real
solution's `ᴴI^{2-γ}u` has a `(log t)^{-κ}` term (`κ = β(2-α) ∈ (0,1)`) so `δ²` blows up, and the
two-sided `deriv` inside `eulerδ` is not meaningful at either endpoint. The boundary conditions are
imposed at `t = 1` and `t = e` as usual. -/
def SolvesBVP (h₁ h₂ u v : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD P.α₁ P.β₁ P.k₁ u t = h₁ t) ∧
  (∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD P.α₂ P.β₂ P.k₂ v t = h₂ t) ∧
  u 1 = 0 ∧ v 1 = 0 ∧
  u (Real.exp 1) = ∑ i, P.lam i * rlInt 1 (P.δ i) v (P.θ i) ∧
  v (Real.exp 1) = ∑ j, P.mu j * rlInt 1 (P.σ j) u (P.η j)

end BVPData

end HadamardFc
