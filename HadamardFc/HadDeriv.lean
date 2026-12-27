import HadamardFc.HHDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# δ-calculus atoms for the Hilfer–Hadamard inversion (Phase 5.2)

The Euler operator `δ = t·d/dt` acting on the two building blocks that appear in the closed form
of `Φ₁` (eq. 3.9 of the paper):

* `eulerδ_log_rpow`   — `δ (log t)^p = p·(log t)^(p-1)`   (so `δ` lowers the log-power by one).
* `eulerδ_hadInt_one` — `δ (ᴴI¹ g) = g`   (the fundamental theorem of calculus for the Hadamard
  measure `ds/s`), stated with the three FTC inputs supplied by the caller.

These are the `n = 1` differentiation facts underlying Theorems 2.5–2.6; together with the power rule
`hadInt_rpow_log` (Lemma 2.6) and the semigroup laws they drive the inversion `seqD (Φ₁) = h₁`.
-/

namespace HadamardFc

open scoped Real
open MeasureTheory

/-- **Transfer of `δ` under `t = e^τ`.** `δ F (e^τ) = d/dτ (F∘exp)(τ)`: the Euler operator `t d/dt`
becomes the ordinary `d/dτ` after the substitution `t = e^τ`. This is the bridge that turns every
Hadamard-derivative identity into its Riemann–Liouville counterpart (together with
`hadInt_eq_rlInt'`). Needs `F` differentiable at `e^τ`. -/
lemma eulerδ_comp_exp {F : ℝ → ℝ} {τ : ℝ} (hF : DifferentiableAt ℝ F (Real.exp τ)) :
    eulerδ F (Real.exp τ) = deriv (fun s => F (Real.exp s)) τ := by
  have hexp : HasDerivAt (fun s => Real.exp s) (Real.exp τ) τ := Real.hasDerivAt_exp τ
  have hcomp : HasDerivAt (fun s => F (Real.exp s)) (deriv F (Real.exp τ) * Real.exp τ) τ :=
    (hF.hasDerivAt).comp τ hexp
  unfold eulerδ
  rw [hcomp.deriv]
  ring

/-- `δ` applied to a log-power lowers the exponent by one: `δ (log t)^p = p·(log t)^(p-1)`,
for `t > 1` (so `log t > 0` and the real power rule applies). -/
lemma eulerδ_log_rpow {p t : ℝ} (ht : 1 < t) :
    eulerδ (fun s => (Real.log s) ^ p) t = p * (Real.log t) ^ (p - 1) := by
  have htne : t ≠ 0 := by positivity
  have hlogne : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htne
  have hd : HasDerivAt (fun s => (Real.log s) ^ p)
      (t⁻¹ * p * (Real.log t) ^ (p - 1)) t := hlog.rpow_const (Or.inl hlogne)
  unfold eulerδ
  rw [hd.deriv,
    show t * (t⁻¹ * p * (Real.log t) ^ (p - 1))
      = (t * t⁻¹) * (p * (Real.log t) ^ (p - 1)) by ring,
    mul_inv_cancel₀ htne, one_mul]

/-- Fundamental theorem of calculus for the Hadamard measure: `δ (ᴴI¹ g) = g`.
`ᴴI¹ g (t) = ∫_1^t g(s)/s ds`, whose `t`-derivative is `g(t)/t`, so `δ` multiplies back by `t`.
The three standard FTC inputs (integrability on `[1,t]`, measurability near `t`, continuity at `t`)
are hypotheses, so the lemma applies at any interior point. -/
lemma eulerδ_hadInt_one {g : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hint : IntervalIntegrable (fun s => g s / s) volume 1 t)
    (hmeas : StronglyMeasurableAtFilter (fun s => g s / s) (nhds t) volume)
    (hcont : ContinuousAt (fun s => g s / s) t) :
    eulerδ (hadInt 1 g) t = g t := by
  have hfun : hadInt 1 g = fun u => ∫ s in (1:ℝ)..u, g s / s := funext (hadInt_one g)
  have hd : HasDerivAt (hadInt 1 g) (g t / t) t := by
    rw [hfun]
    simpa using intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  unfold eulerδ
  rw [hd.deriv, mul_comm, div_mul_cancel₀ _ ht]

end HadamardFc
