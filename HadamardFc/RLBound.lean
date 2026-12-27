import HadamardFc.RLDef

/-!
# Bounds for the Riemann–Liouville integral (Lemmas 1.4, 1.5)

* `integral_rlKernel` : `∫_a^t (t-s)^(α-1) ds = (t-a)^α / α` (helper).
* `rlInt_abs_le` (1.5) : `|rlInt a α f t| ≤ rlInt a α |f| t`.
* `rlInt_abs_le_of_le` (1.4) : if `|f| ≤ C` on `[a,t]` then
  `|rlInt a α f t| ≤ C (t-a)^α / Γ(α+1)`.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory

variable {a t α : ℝ}

/-- The integral of the Riemann–Liouville kernel over `[a, t]`. (The orientation of
`integral_rpow` makes `a ≤ t` unnecessary here.) -/
lemma integral_rlKernel (hα : 0 < α) :
    ∫ s in a..t, (t - s) ^ (α - 1) = (t - a) ^ α / α := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (α - 1)) t, sub_self,
      integral_rpow (Or.inl (show (-1 : ℝ) < α - 1 by linarith))]
  have he : α - 1 + 1 = α := by ring
  rw [he, Real.zero_rpow (ne_of_gt hα), sub_zero]

/-- The Riemann–Liouville kernel is nonnegative on `[a, t]`. -/
lemma rlKernel_nonneg {s : ℝ} (hs : s ≤ t) : 0 ≤ (t - s) ^ (α - 1) :=
  Real.rpow_nonneg (by linarith) _

/-- Lemma 1.5. The absolute value of the Riemann–Liouville integral is bounded by the integral of
the absolute value of the integrand. -/
lemma rlInt_abs_le {f : ℝ → ℝ} (hα : 0 < α) (hat : a ≤ t) :
    |rlInt a α f t| ≤ rlInt a α (fun s => |f s|) t := by
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  unfold rlInt
  rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hΓ).le
  calc |∫ s in a..t, (t - s) ^ (α - 1) * f s|
      ≤ ∫ s in a..t, |(t - s) ^ (α - 1) * f s| :=
        intervalIntegral.abs_integral_le_integral_abs hat
    _ = ∫ s in a..t, (t - s) ^ (α - 1) * |f s| := by
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [Set.uIcc_of_le hat] at hs
        rw [abs_mul, abs_of_nonneg (rlKernel_nonneg hs.2)]

/-- Lemma 1.4. Sup bound for the Riemann–Liouville integral. -/
lemma rlInt_abs_le_of_le {f : ℝ → ℝ} {C : ℝ} (hα : 0 < α) (hat : a ≤ t)
    (hf : ContinuousOn f (Set.Icc a t)) (hbound : ∀ s ∈ Set.Icc a t, |f s| ≤ C) :
    |rlInt a α f t| ≤ C * (t - a) ^ α / Real.Gamma (α + 1) := by
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hintK : IntervalIntegrable (fun s => (t - s) ^ (α - 1)) volume a t :=
    rlKernel_intervalIntegrable hα
  have hintKf : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * f s) volume a t :=
    rlIntegrand_intervalIntegrable hα hat hf
  -- bound the raw integral
  have hraw : |∫ s in a..t, (t - s) ^ (α - 1) * f s| ≤ (t - a) ^ α / α * C := by
    calc |∫ s in a..t, (t - s) ^ (α - 1) * f s|
        ≤ ∫ s in a..t, |(t - s) ^ (α - 1) * f s| :=
          intervalIntegral.abs_integral_le_integral_abs hat
      _ ≤ ∫ s in a..t, (t - s) ^ (α - 1) * C := by
          refine intervalIntegral.integral_mono_on hat hintKf.abs (hintK.mul_const C) ?_
          intro s hs
          rw [abs_mul, abs_of_nonneg (rlKernel_nonneg hs.2)]
          exact mul_le_mul_of_nonneg_left (hbound s hs) (rlKernel_nonneg hs.2)
      _ = (t - a) ^ α / α * C := by
          rw [intervalIntegral.integral_mul_const, integral_rlKernel hα]
  -- assemble, using Γ(α+1) = α Γ(α)
  unfold rlInt
  rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ), Real.Gamma_add_one (ne_of_gt hα)]
  calc (Real.Gamma α)⁻¹ * |∫ s in a..t, (t - s) ^ (α - 1) * f s|
      ≤ (Real.Gamma α)⁻¹ * ((t - a) ^ α / α * C) :=
        mul_le_mul_of_nonneg_left hraw (inv_pos.mpr hΓ).le
    _ = C * (t - a) ^ α / (α * Real.Gamma α) := by
        field_simp

end HadamardFc
