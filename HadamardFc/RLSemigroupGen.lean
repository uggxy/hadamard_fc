import HadamardFc.RLSemigroupAC

/-!
# General-order `L¹` fractional semigroup `I^a (I^b f) = I^{a+b} f` (`a + b ≥ 1`)

`rlInt_frac_semigroup_oneSum` covers `a + b = 1`. The forward Hilfer–Hadamard inversion (Lemma 3.1
`⟹`, 5.3c) needs the general composition applied to the **singular** inner integrand `δw`
(`w = ᴴI^{2-γ}u`, singular `∼σ^{p-1}` at the base), with exponent sums `a+b = γ ∈ (1,2)`. This file
proves the semigroup for `L¹` `f` under `1 ≤ a + b` (so the Beta kernel `(t-r)^{a+b-1}` stays
bounded, keeping the double integral finite against any `L¹` `f`). Same Fubini+Beta skeleton as the
`oneSum` version, but the inner Beta integral no longer collapses to `(t-r)^0`.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory Set

/-- The two-exponent Beta kernel `(t-s)^{a-1}·(s-r)^{b-1}` is integrable on `[r,t]` for `a,b > 0`. -/
lemma twoKernel_intervalIntegrable {a b r t : ℝ} (ha : 0 < a) (hb : 0 < b) (hrt : r < t) :
    IntervalIntegrable (fun s => (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) volume r t := by
  have hmid1 : r < (r + t) / 2 := by linarith
  have hmid2 : (r + t) / 2 < t := by linarith
  refine IntervalIntegrable.trans (b := (r + t) / 2) ?_ ?_
  · -- on `[r, mid]`: `(s-r)^{b-1}` singular at `r`, `(t-s)^{a-1}` continuous
    have hsing : IntervalIntegrable (fun s => (s - r) ^ (b - 1)) volume r ((r + t) / 2) := by
      have hb0 := (intervalIntegral.intervalIntegrable_rpow'
        (a := (0:ℝ)) (b := (r + t) / 2 - r) (by linarith : (-1 : ℝ) < b - 1)).comp_sub_right r
      rwa [show (0 : ℝ) + r = r by ring, show (r + t) / 2 - r + r = (r + t) / 2 by ring] at hb0
    have hcont : ContinuousOn (fun s => (t - s) ^ (a - 1)) (Set.uIcc r ((r + t) / 2)) := by
      rw [Set.uIcc_of_le hmid1.le]
      refine (continuousOn_const.sub continuousOn_id).rpow_const (fun s hs => ?_)
      exact Or.inl (ne_of_gt (show (0 : ℝ) < t - s by have := hs.2; linarith))
    exact hsing.continuousOn_mul hcont
  · -- on `[mid, t]`: `(t-s)^{a-1}` singular at `t`, `(s-r)^{b-1}` continuous
    have hsing : IntervalIntegrable (fun s => (t - s) ^ (a - 1)) volume ((r + t) / 2) t :=
      rlKernel_intervalIntegrable ha
    have hcont : ContinuousOn (fun s => (s - r) ^ (b - 1)) (Set.uIcc ((r + t) / 2) t) := by
      rw [Set.uIcc_of_le hmid2.le]
      refine (continuousOn_id.sub continuousOn_const).rpow_const (fun s hs => ?_)
      exact Or.inl (ne_of_gt (show (0 : ℝ) < s - r by have := hs.1; linarith))
    exact hsing.mul_continuousOn hcont

/-- **`L¹` integrability of the triangular kernel**, general order, `a + b ≥ 1`. -/
lemma sgKer_integrable_gen {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a + b)
    {f : ℝ → ℝ} (hint : IntervalIntegrable f volume 0 t) :
    Integrable (Function.uncurry (sgKer t a b f))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  have hfabs : IntegrableOn (fun r => |f r|) (Ioc 0 t) volume := hint.1.abs
  have hf_aesm : AEStronglyMeasurable f μ := hint.1.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (Function.uncurry (sgKer t a b f)) (μ.prod μ) := by
    rw [uncurry_sgKer_eq]
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    refine (((measurable_const.sub measurable_fst).pow_const (a - 1)).aestronglyMeasurable).mul ?_
    exact (((measurable_fst.sub measurable_snd).pow_const (b - 1)).aestronglyMeasurable).mul
      hf_aesm.comp_snd
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (show ∀ᵐ r ∂μ, r ≠ t by rw [hμ]; exact ae_restrict_of_ae (by rw [ae_iff]; simp))]
      with r hr hrne
    have hrt' : r < t := lt_of_le_of_ne hr.2 hrne
    have hsub : Icc r t ⊆ Ioc 0 t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have heq : (fun s => Function.uncurry (sgKer t a b f) (s, r))
        =ᵐ[μ] (Icc r t).indicator (fun s => (t - s) ^ (a - 1) * ((s - r) ^ (b - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Icc]
      by_cases h : r ≤ s
      · simp [h, hs.2]
      · simp [h]
    rw [integrable_congr heq, integrable_indicator_iff measurableSet_Icc]
    show Integrable _ (μ.restrict (Icc r t))
    rw [hμ, Measure.restrict_restrict_of_subset hsub]
    have hker : IntervalIntegrable (fun s => (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) volume r t :=
      twoKernel_intervalIntegrable ha hb hrt'
    have hkerOn : IntegrableOn (fun s => (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) (Icc r t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hrt'.le).mp hker
    refine IntegrableOn.congr_fun (hkerOn.mul_const (f r)) (fun s _ => ?_) measurableSet_Icc
    ring
  · -- component 2: `r ↦ ΓaΓb/Γ(a+b)·(t-r)^{a+b-1}·|f r|`, integrable since `a+b-1 ≥ 0`
    have hcontk : ContinuousOn (fun r => (t - r) ^ (a + b - 1)) (Icc 0 t) :=
      (continuousOn_const.sub continuousOn_id).rpow_const
        (fun r _ => Or.inr (by linarith : (0:ℝ) ≤ a + b - 1))
    have hintk : IntegrableOn (fun r => (t - r) ^ (a + b - 1) * |f r|) (Ioc 0 t) volume :=
      IntegrableOn.continuousOn_mul_of_subset hcontk hfabs isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self
    have hconst : Integrable
        (fun r => Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)
          * ((t - r) ^ (a + b - 1) * |f r|)) μ := by
      rw [hμ]; exact hintk.const_mul _
    refine hconst.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (show ∀ᵐ r ∂μ, r ≠ t by rw [hμ]; exact ae_restrict_of_ae (by rw [ae_iff]; simp))]
      with r hr hrne
    have hrt' : r < t := lt_of_le_of_ne hr.2 hrne
    have hsub : Icc r t ⊆ Ioc 0 t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have hnormeq : (fun s => ‖Function.uncurry (sgKer t a b f) (s, r)‖)
        =ᵐ[μ] (Icc r t).indicator (fun s => (t - s) ^ (a - 1) * ((s - r) ^ (b - 1) * |f r|)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Icc, Real.norm_eq_abs]
      by_cases h : r ≤ s
      · rw [if_pos h, if_pos ⟨h, hs.2⟩, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ t - s) _),
          abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ s - r) _)]
      · rw [if_neg h, if_neg (fun hc => h hc.1), abs_zero]
    rw [integral_congr_ae hnormeq, MeasureTheory.integral_indicator measurableSet_Icc,
        hμ, Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
        ← integral_of_le hrt'.le]
    have hcalc : (∫ s in r..t, (t - s) ^ (a - 1) * ((s - r) ^ (b - 1) * |f r|))
        = (∫ s in r..t, (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) * |f r| := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr (fun s _ => ?_); ring
    rw [hcalc, kernel_s_integral ha hb hrt']; ring

/-- Fubini swap (`rlInt_swap`) for `L¹` `f`, general order, `a + b ≥ 1`. -/
lemma rlInt_swap_gen {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a + b) (ht : 0 < t)
    {f : ℝ → ℝ} (hint : IntervalIntegrable f volume 0 t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (a - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ (b - 1) * f r)
      = ∫ r in (0 : ℝ)..t, (∫ s in r..t, (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) * f r := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  have hsg := sgKer_integrable_gen ha hb hab hint
  have hInnerR : ∀ s ∈ Ioc (0 : ℝ) t, (∫ r, sgKer t a b f s r ∂μ)
      = (t - s) ^ (a - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ (b - 1) * f r := by
    intro s hs
    have has : (0 : ℝ) ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have heq : (fun r => sgKer t a b f s r)
        =ᵐ[μ] (Ioc 0 s).indicator (fun r => (t - s) ^ (a - 1) * ((s - r) ^ (b - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [sgKer, Set.indicator_apply, Set.mem_Ioc]
      by_cases h : r ≤ s
      · simp [h, hr.1]
      · simp [h]
    rw [integral_congr_ae heq, MeasureTheory.integral_indicator measurableSet_Ioc, hμ,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hst), ← integral_of_le has,
        intervalIntegral.integral_const_mul]
  have hInnerS : ∀ r ∈ Ioc (0 : ℝ) t, (∫ s, sgKer t a b f s r ∂μ)
      = (∫ s in r..t, (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) * f r := by
    intro r hr
    have har : (0 : ℝ) ≤ r := hr.1.le
    have hrt : r ≤ t := hr.2
    have hsub : Icc r t ⊆ Ioc 0 t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have heq : (fun s => sgKer t a b f s r)
        =ᵐ[μ] (Icc r t).indicator (fun s => (t - s) ^ (a - 1) * ((s - r) ^ (b - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [sgKer, Set.indicator_apply, Set.mem_Icc]
      by_cases h : r ≤ s
      · simp [h, hs.2]
      · simp [h]
    have hfun : (fun s => (t - s) ^ (a - 1) * ((s - r) ^ (b - 1) * f r))
        = fun s => ((t - s) ^ (a - 1) * (s - r) ^ (b - 1)) * f r := by funext s; ring
    rw [integral_congr_ae heq, MeasureTheory.integral_indicator measurableSet_Icc, hμ,
        Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
        ← integral_of_le hrt, hfun, intervalIntegral.integral_mul_const]
  calc (∫ s in (0 : ℝ)..t, (t - s) ^ (a - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ (b - 1) * f r)
      = ∫ s, (∫ r, sgKer t a b f s r ∂μ) ∂μ := by
        rw [hμ, integral_of_le ht.le]
        exact setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs => (hInnerR s hs).symm)
    _ = ∫ r, (∫ s, sgKer t a b f s r ∂μ) ∂μ := integral_integral_swap hsg
    _ = ∫ r in (0 : ℝ)..t, (∫ s in r..t, (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) * f r := by
        rw [hμ, integral_of_le ht.le]
        exact setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun r hr => hInnerS r hr)

/-- **General-order `L¹` fractional semigroup**, `a, b > 0`, `a + b ≥ 1`:
`I^a (I^b f) = I^{a+b} f` for `f` interval-integrable on `[0,t]`. -/
theorem rlInt_frac_semigroup_gen {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a + b) (ht : 0 < t)
    {f : ℝ → ℝ} (hint : IntervalIntegrable f volume 0 t) :
    rlInt 0 a (rlInt 0 b f) t = rlInt 0 (a + b) f t := by
  have hΓa : Real.Gamma a ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha)
  have hΓb : Real.Gamma b ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hb)
  have hΓab : Real.Gamma (a + b) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have e1 : (∫ s in (0 : ℝ)..t, (t - s) ^ (a - 1) * rlInt 0 b f s)
      = (Real.Gamma b)⁻¹
        * ∫ s in (0 : ℝ)..t, (t - s) ^ (a - 1) * ∫ r in (0 : ℝ)..s, (s - r) ^ (b - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [rlInt]; ring
  have e2 : (∫ r in (0 : ℝ)..t, (∫ s in r..t, (t - s) ^ (a - 1) * (s - r) ^ (b - 1)) * f r)
      = (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))
        * ∫ r in (0 : ℝ)..t, (t - r) ^ ((a + b) - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul, integral_of_le ht.le, integral_of_le ht.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hnt : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by rw [ae_iff]; simp
    filter_upwards [hnt] with r hrne hrmem
    have hrt' : r < t := lt_of_le_of_ne hrmem.2 hrne
    rw [kernel_s_integral ha hb hrt']; ring
  have key : rlInt 0 a (rlInt 0 b f) t
      = (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
        * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))
        * ∫ r in (0 : ℝ)..t, (t - r) ^ ((a + b) - 1) * f r := by
    rw [rlInt, e1, rlInt_swap_gen ha hb hab ht hint, e2]; ring
  rw [key, rlInt]
  field_simp

/-- **General-order `L¹` Hadamard semigroup** (`a, b > 0`, `a + b ≥ 1`), at `t = e^τ` with `τ > 0`:
`ᴴI^a (ᴴI^b f) = ᴴI^{a+b} f`, for `f∘exp` interval-integrable on `[0,τ]` (singular `f` allowed). -/
theorem hadInt_frac_semigroup_gen {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a + b)
    {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hint : IntervalIntegrable (fun σ => f (Real.exp σ)) volume 0 τ) :
    hadInt a (hadInt b f) (Real.exp τ) = hadInt (a + b) f (Real.exp τ) := by
  rw [hadInt_eq_rlInt a (hadInt b f) hτ.le]
  have hcongr : rlInt 0 a (fun σ => hadInt b f (Real.exp σ)) τ
      = rlInt 0 a (rlInt 0 b (fun ρ => f (Real.exp ρ))) τ := by
    show (Real.Gamma a)⁻¹ * ∫ s in (0:ℝ)..τ, (τ - s) ^ (a - 1) * hadInt b f (Real.exp s)
       = (Real.Gamma a)⁻¹ * ∫ s in (0:ℝ)..τ, (τ - s) ^ (a - 1)
           * rlInt 0 b (fun ρ => f (Real.exp ρ)) s
    congr 1
    refine intervalIntegral.integral_congr (fun σ hσ => ?_)
    rw [Set.uIcc_of_le hτ.le] at hσ
    rw [hadInt_eq_rlInt b f hσ.1]
  rw [hcongr, rlInt_frac_semigroup_gen ha hb hab hτ hint, ← hadInt_eq_rlInt (a + b) f hτ.le]

end HadamardFc
