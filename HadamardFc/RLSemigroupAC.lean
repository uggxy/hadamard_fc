import HadamardFc.RLSemigroup
import HadamardFc.HadInversion

/-!
# L¹ fractional semigroup `I^κ (I^{1-κ} f) = I¹ f`

`rlInt_semigroup` needs a *continuous* integrand (it bounds `f` by `sup |f|`). For the AC/`⟸`
direction the inner function `f = G'` is only continuous on `Ioc 0 t` (singular at the base) and
`L¹` on `[0,t]`. This file proves the semigroup for exponents summing to `1`
(`I^κ (I^{1-κ} f) = I¹ f`), which is exactly what the AC fractional inversion needs. Using
`integrable_prod_iff'` (integrate the `s`-variable first) the inner Beta integral collapses to
`(t-r)^{κ+(1-κ)-1} = (t-r)^0 = 1`, so the double kernel is integrable against any `L¹` `f`.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory Set

/-- Shifted double-singular Beta kernel `(t-s)^{κ-1}·(s-r)^{-κ}` integrable on `[r,t]`
(`betaKernel_intervalIntegrable` shifted by `r`). -/
lemma betaKernel_shift_intervalIntegrable {κ r t : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hrt : r < t) :
    IntervalIntegrable (fun s => (t - s) ^ (κ - 1) * (s - r) ^ (-κ)) volume r t := by
  have hbase := betaKernel_intervalIntegrable hκ0 hκ1 (show (0 : ℝ) < t - r by linarith)
  have hshift := hbase.comp_sub_right r
  have hrw : (fun s => (t - r - (s - r)) ^ (κ - 1) * (s - r) ^ (-κ))
      = fun s => (t - s) ^ (κ - 1) * (s - r) ^ (-κ) := by
    funext s; rw [show t - r - (s - r) = t - s by ring]
  rw [show (0 : ℝ) + r = r by ring, show t - r + r = t by ring, hrw] at hshift
  exact hshift

/-- **L¹ integrability of the triangular kernel** for exponents summing to `1`. For `f`
continuous on `Ioc 0 t` and `L¹` on `[0,t]`, `sgKer t κ (1-κ) f` is integrable on the product. -/
lemma sgKer_integrable_oneSum {κ t : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (_ht : 0 < t) {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume 0 t) :
    Integrable (Function.uncurry (sgKer t κ (1 - κ) f))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  have hfabs : IntegrableOn (fun r => |f r|) (Ioc 0 t) volume := hint.1.abs
  have hf_aesm : AEStronglyMeasurable f μ := hint.1.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (Function.uncurry (sgKer t κ (1 - κ) f)) (μ.prod μ) := by
    rw [uncurry_sgKer_eq]
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    refine (((measurable_const.sub measurable_fst).pow_const (κ - 1)).aestronglyMeasurable).mul ?_
    exact (((measurable_fst.sub measurable_snd).pow_const ((1 - κ) - 1)).aestronglyMeasurable).mul
      hf_aesm.comp_snd
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · -- component 1: for a.e. `r`, the `s`-slice is integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (show ∀ᵐ r ∂μ, r ≠ t by rw [hμ]; exact ae_restrict_of_ae (by rw [ae_iff]; simp))]
      with r hr hrne
    have hrt' : r < t := lt_of_le_of_ne hr.2 hrne
    have hsub : Icc r t ⊆ Ioc 0 t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have heq : (fun s => Function.uncurry (sgKer t κ (1 - κ) f) (s, r))
        =ᵐ[μ] (Icc r t).indicator (fun s => (t - s) ^ (κ - 1) * ((s - r) ^ ((1 - κ) - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Icc]
      by_cases h : r ≤ s
      · simp [h, hs.2]
      · simp [h]
    rw [integrable_congr heq, integrable_indicator_iff measurableSet_Icc]
    show Integrable _ (μ.restrict (Icc r t))
    rw [hμ, Measure.restrict_restrict_of_subset hsub]
    have hker : IntervalIntegrable (fun s => (t - s) ^ (κ - 1) * (s - r) ^ (-κ)) volume r t :=
      betaKernel_shift_intervalIntegrable hκ0 hκ1 hrt'
    have hkerOn : IntegrableOn (fun s => (t - s) ^ (κ - 1) * (s - r) ^ (-κ)) (Icc r t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hrt'.le).mp hker
    refine IntegrableOn.congr_fun (hkerOn.mul_const (f r)) (fun s _ => ?_) measurableSet_Icc
    rw [show (1 : ℝ) - κ - 1 = -κ by ring]; ring
  · -- component 2: `r ↦ ∫ s, ‖sgKer s r‖` is integrable (equals `Γκ·Γ(1-κ)·|f r|`)
    have hconst : Integrable
        (fun r => Real.Gamma κ * Real.Gamma (1 - κ) * |f r|) μ := by
      rw [hμ]; exact hfabs.const_mul _
    refine hconst.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (show ∀ᵐ r ∂μ, r ≠ t by rw [hμ]; exact ae_restrict_of_ae (by rw [ae_iff]; simp))]
      with r hr hrne
    have hrt' : r < t := lt_of_le_of_ne hr.2 hrne
    have hsub : Icc r t ⊆ Ioc 0 t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have hnormeq : (fun s => ‖Function.uncurry (sgKer t κ (1 - κ) f) (s, r)‖)
        =ᵐ[μ] (Icc r t).indicator (fun s => (t - s) ^ (κ - 1) * ((s - r) ^ (-κ) * |f r|)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Icc, Real.norm_eq_abs]
      by_cases h : r ≤ s
      · rw [if_pos h, if_pos ⟨h, hs.2⟩, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ t - s) _),
          abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ s - r) _),
          show ((1 : ℝ) - κ) - 1 = -κ by ring]
      · rw [if_neg h, if_neg (fun hc => h hc.1), abs_zero]
    rw [integral_congr_ae hnormeq, MeasureTheory.integral_indicator measurableSet_Icc,
        hμ, Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
        ← integral_of_le hrt'.le]
    have hcalc : (∫ s in r..t, (t - s) ^ (κ - 1) * ((s - r) ^ (-κ) * |f r|))
        = (∫ s in r..t, (t - s) ^ (κ - 1) * (s - r) ^ ((1 - κ) - 1)) * |f r| := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      rw [show ((1 : ℝ) - κ) - 1 = -κ by ring]; ring
    rw [hcalc, kernel_s_integral hκ0 hβ hrt', show κ + (1 - κ) = 1 by ring,
        show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, Real.Gamma_one]
    ring

/-- Fubini swap (`rlInt_swap`) for `L¹` `f`, exponents summing to `1`. -/
lemma rlInt_swap_oneSum {κ t : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (ht : 0 < t) {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume 0 t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ ((1 - κ) - 1) * f r)
      = ∫ r in (0 : ℝ)..t,
          (∫ s in r..t, (t - s) ^ (κ - 1) * (s - r) ^ ((1 - κ) - 1)) * f r := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  have hsg := sgKer_integrable_oneSum hκ0 hκ1 ht hint
  have hInnerR : ∀ s ∈ Ioc (0 : ℝ) t, (∫ r, sgKer t κ (1 - κ) f s r ∂μ)
      = (t - s) ^ (κ - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ ((1 - κ) - 1) * f r := by
    intro s hs
    have has : (0 : ℝ) ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have heq : (fun r => sgKer t κ (1 - κ) f s r)
        =ᵐ[μ] (Ioc 0 s).indicator
          (fun r => (t - s) ^ (κ - 1) * ((s - r) ^ ((1 - κ) - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [sgKer, Set.indicator_apply, Set.mem_Ioc]
      by_cases h : r ≤ s
      · simp [h, hr.1]
      · simp [h]
    rw [integral_congr_ae heq, MeasureTheory.integral_indicator measurableSet_Ioc, hμ,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hst), ← integral_of_le has,
        intervalIntegral.integral_const_mul]
  have hInnerS : ∀ r ∈ Ioc (0 : ℝ) t, (∫ s, sgKer t κ (1 - κ) f s r ∂μ)
      = (∫ s in r..t, (t - s) ^ (κ - 1) * (s - r) ^ ((1 - κ) - 1)) * f r := by
    intro r hr
    have har : (0 : ℝ) ≤ r := hr.1.le
    have hrt : r ≤ t := hr.2
    have hsub : Icc r t ⊆ Ioc 0 t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have heq : (fun s => sgKer t κ (1 - κ) f s r)
        =ᵐ[μ] (Icc r t).indicator
          (fun s => (t - s) ^ (κ - 1) * ((s - r) ^ ((1 - κ) - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [sgKer, Set.indicator_apply, Set.mem_Icc]
      by_cases h : r ≤ s
      · simp [h, hs.2]
      · simp [h]
    have hfun : (fun s => (t - s) ^ (κ - 1) * ((s - r) ^ ((1 - κ) - 1) * f r))
        = fun s => ((t - s) ^ (κ - 1) * (s - r) ^ ((1 - κ) - 1)) * f r := by funext s; ring
    rw [integral_congr_ae heq, MeasureTheory.integral_indicator measurableSet_Icc, hμ,
        Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
        ← integral_of_le hrt, hfun, intervalIntegral.integral_mul_const]
  calc (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ ((1 - κ) - 1) * f r)
      = ∫ s, (∫ r, sgKer t κ (1 - κ) f s r ∂μ) ∂μ := by
        rw [hμ, integral_of_le ht.le]
        refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs => ?_)
        exact (hInnerR s hs).symm
    _ = ∫ r, (∫ s, sgKer t κ (1 - κ) f s r ∂μ) ∂μ := integral_integral_swap hsg
    _ = ∫ r in (0 : ℝ)..t, (∫ s in r..t, (t - s) ^ (κ - 1) * (s - r) ^ ((1 - κ) - 1)) * f r := by
        rw [hμ, integral_of_le ht.le]
        refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun r hr => ?_)
        exact hInnerS r hr

/-- **L¹ fractional semigroup, `α + β = 1`.** `I^κ (I^{1-κ} f) = I¹ f` for `f` interval-integrable
on `[0,t]`. The `hcap` identity of the AC fractional inversion. -/
theorem rlInt_frac_semigroup_oneSum {κ t : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (ht : 0 < t) {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume 0 t) :
    rlInt 0 κ (rlInt 0 (1 - κ) f) t = rlInt 0 1 f t := by
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  have hΓκ : Real.Gamma κ ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hκ0)
  have hΓβ : Real.Gamma (1 - κ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have e1 : (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * rlInt 0 (1 - κ) f s)
      = (Real.Gamma (1 - κ))⁻¹
        * ∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ ((1 - κ) - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [rlInt]; ring
  have e2 : (∫ r in (0 : ℝ)..t,
        (∫ s in r..t, (t - s) ^ (κ - 1) * (s - r) ^ ((1 - κ) - 1)) * f r)
      = (Real.Gamma κ * Real.Gamma (1 - κ) / Real.Gamma 1)
        * ∫ r in (0 : ℝ)..t, (t - r) ^ ((1 : ℝ) - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul, integral_of_le ht.le, integral_of_le ht.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hnt : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by rw [ae_iff]; simp
    filter_upwards [hnt] with r hrne hrmem
    have hrt' : r < t := lt_of_le_of_ne hrmem.2 hrne
    rw [kernel_s_integral hκ0 hβ hrt', show κ + (1 - κ) = 1 by ring]; ring
  have key : rlInt 0 κ (rlInt 0 (1 - κ) f) t
      = (Real.Gamma κ)⁻¹ * (Real.Gamma (1 - κ))⁻¹
        * (Real.Gamma κ * Real.Gamma (1 - κ) / Real.Gamma 1)
        * ∫ r in (0 : ℝ)..t, (t - r) ^ ((1 : ℝ) - 1) * f r := by
    rw [rlInt, e1, rlInt_swap_oneSum hκ0 hκ1 ht hint, e2]; ring
  rw [key, rlInt]
  rw [Real.Gamma_one]
  field_simp

end HadamardFc

