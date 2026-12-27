import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemann–Liouville fractional integral on `[a, t]`

This file defines the (left) Riemann–Liouville fractional integral of order `α` with base point
`a`, following Definition 2.1 of the paper:

  `(I^α_{a⁺} f)(t) = 1/Γ(α) ∫_a^t (t - s)^(α-1) f(s) ds`.

We keep the base point `a` as an explicit parameter (design decision D1): the case `a = 0` recovers
the Riemann–Liouville integral on `[0,1]` used for the change-of-variables transfer, and `a = 1`
gives the integrals `I^{δ_i}_{1⁺}`, `I^{σ_j}_{1⁺}` appearing in the boundary conditions.

The kernel exponent uses `Real.rpow` (notation `(t - s) ^ (α - 1)`), so `α` ranges over the reals.
At the right endpoint `s = t` the kernel is `0 ^ (α - 1)`, which `rpow` sends to `0` whenever
`α ≠ 1`; this single point does not affect the integral.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory

/-- The Riemann–Liouville fractional integral of order `α` with base point `a`, evaluated at `t`:
`(I^α_{a⁺} f)(t) = 1/Γ(α) · ∫_a^t (t - s) ^ (α - 1) · f s ds`. -/
noncomputable def rlInt (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in a..t, (t - s) ^ (α - 1) * f s

/-- The Riemann–Liouville kernel `s ↦ (t - s) ^ (α - 1)` is interval integrable on `[a, t]`,
for `0 < α`. The singularity at `s = t` (when `α < 1`) is integrable because `α - 1 > -1`. -/
lemma rlKernel_intervalIntegrable {a t α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun s => (t - s) ^ (α - 1)) volume a t := by
  have h : -1 < α - 1 := by linarith
  have := (intervalIntegrable_rpow' (a := t - a) (b := 0) h).comp_sub_left t
  simpa using this

/-- Lemma 1.1. The full Riemann–Liouville integrand `s ↦ (t - s) ^ (α - 1) * f s` is interval
integrable on `[a, t]`, for `0 < α`, `a ≤ t`, and `f` continuous on `[a, t]`. This underlies every
later rewriting of `rlInt`, so none of them relies on an integral's junk value. -/
lemma rlIntegrand_intervalIntegrable {a t α : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hat : a ≤ t)
    (hf : ContinuousOn f (Set.Icc a t)) :
    IntervalIntegrable (fun s => (t - s) ^ (α - 1) * f s) volume a t :=
  (rlKernel_intervalIntegrable hα).mul_continuousOn (by rwa [Set.uIcc_of_le hat])

/-- Lemma 1.3. The Riemann–Liouville integral evaluated at the base point is `0`. -/
@[simp] lemma rlInt_self (a α : ℝ) (f : ℝ → ℝ) : rlInt a α f a = 0 := by
  simp [rlInt]

/-- Lemma 1.9. At order `1` the Riemann–Liouville integral is the ordinary integral. -/
lemma rlInt_one (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : rlInt a 1 f t = ∫ s in a..t, f s := by
  simp [rlInt, Real.Gamma_one]

end HadamardFc
