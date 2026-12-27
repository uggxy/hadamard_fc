import HadamardFc.RLBound

/-!
# Continuity of the Riemann–Liouville integral (Lemma 1.7)

`rlInt a α f` is continuous on `[a, b]` when `f` is. The singular kernel `(t-s)^(α-1)` prevents a
direct joint-continuity argument, so we substitute `s = (t-a)·x + a` to move to the fixed interval
`[0,1]`:

  `rlInt a α f t = Γ(α)⁻¹ · (t-a)^α · ∫₀¹ (1-x)^(α-1) f((t-a)x+a) dx`   (`rlInt_eq_unitInterval`).

In this form the kernel singularity sits at the fixed endpoint `x = 1`, independent of `t`, and
continuity in `t` follows from dominated convergence (`continuousWithinAt_of_dominated_interval`),
dominated by `(1-x)^(α-1)·M` with `M` a bound for `|f|` on `[a,b]`.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory

/-- Change of variables `s = (t-a)·x + a` sending `[0,1]` onto `[a,t]`. -/
lemma rlInt_eq_unitInterval {a t α : ℝ} (hα : 0 < α) (hat : a ≤ t) (f : ℝ → ℝ) :
    rlInt a α f t
      = (Real.Gamma α)⁻¹ * ((t - a) ^ α
          * ∫ x in (0:ℝ)..1, (1 - x) ^ (α - 1) * f ((t - a) * x + a)) := by
  rcases eq_or_lt_of_le hat with h | h
  · rw [← h]; simp [Real.zero_rpow (ne_of_gt hα)]
  · have hdpos : 0 < t - a := by linarith
    have hdne : t - a ≠ 0 := ne_of_gt hdpos
    unfold rlInt
    congr 1
    have hstep := intervalIntegral.integral_comp_mul_add (a := (0:ℝ)) (b := 1)
      (f := fun s => (t - s) ^ (α - 1) * f s) hdne a
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hstep
    rw [show t - a + a = t by ring] at hstep
    have hcongr : (∫ x in (0:ℝ)..1, (t - ((t - a) * x + a)) ^ (α - 1) * f ((t - a) * x + a))
        = (t - a) ^ (α - 1) * ∫ x in (0:ℝ)..1, (1 - x) ^ (α - 1) * f ((t - a) * x + a) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have e1 : t - ((t - a) * x + a) = (t - a) * (1 - x) := by ring
      rw [e1, Real.mul_rpow hdpos.le (by linarith : (0:ℝ) ≤ 1 - x)]
      ring
    have hmul : (∫ s in a..t, (t - s) ^ (α - 1) * f s)
        = (t - a) * ∫ x in (0:ℝ)..1, (t - ((t - a) * x + a)) ^ (α - 1) * f ((t - a) * x + a) := by
      rw [hstep, ← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
    have hpow : (t - a) * (t - a) ^ (α - 1) = (t - a) ^ α := by
      have h' := Real.rpow_add hdpos 1 (α - 1)
      rw [Real.rpow_one, show (1:ℝ) + (α - 1) = α by ring] at h'
      exact h'.symm
    rw [hmul, hcongr, ← mul_assoc, hpow]

/-- Lemma 1.7. The Riemann–Liouville integral of a continuous function is continuous. -/
theorem rlInt_continuousOn {a b α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (rlInt a α f) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hf.abs)
  -- hM : M ∈ upperBounds (|f| '' Icc a b); turn into a pointwise bound
  have hMle : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx => hM (Set.mem_image_of_mem _ hx)
  -- the affine map `x ↦ (t-a)x+a` keeps `[0,1]×[a,b]` inside `[a,b]`
  have memIcc : ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0:ℝ) 1,
      (t - a) * x + a ∈ Set.Icc a b := by
    intro t ht x hx
    obtain ⟨ht1, ht2⟩ := ht; obtain ⟨hx0, hx1⟩ := hx
    have hta : 0 ≤ t - a := by linarith
    have hlo : 0 ≤ (t - a) * x := mul_nonneg hta hx0
    have hhi : (t - a) * x ≤ t - a := by
      calc (t - a) * x ≤ (t - a) * 1 := mul_le_mul_of_nonneg_left hx1 hta
        _ = t - a := mul_one _
    exact ⟨by linarith, by linarith⟩
  -- the ∫₀¹ part is continuous in t
  have hInt : ContinuousOn
      (fun t => ∫ x in (0:ℝ)..1, (1 - x) ^ (α - 1) * f ((t - a) * x + a)) (Set.Icc a b) := by
    intro t₀ ht₀
    have hIoc : Set.uIoc (0:ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le (by norm_num)
    have hmaps : ∀ t ∈ Set.Icc a b, Set.MapsTo (fun x => (t - a) * x + a) (Set.Ioc (0:ℝ) 1)
        (Set.Icc a b) := fun t ht x hx => memIcc t ht x ⟨hx.1.le, hx.2⟩
    refine continuousWithinAt_of_dominated_interval
      (bound := fun x => (1 - x) ^ (α - 1) * M) ?_ ?_ ?_ ?_
    · -- AE strong measurability near t₀
      refine eventually_nhdsWithin_of_forall (fun t ht => ?_)
      rw [hIoc]
      have hker : AEStronglyMeasurable (fun x => (1 - x) ^ (α - 1))
          (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
        (rlKernel_intervalIntegrable (a := (0:ℝ)) (t := 1) hα).1.aestronglyMeasurable
      have hfc : AEStronglyMeasurable (fun x => f ((t - a) * x + a))
          (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
        (hf.comp (Continuous.continuousOn (by fun_prop)) (hmaps t ht)).aestronglyMeasurable
          measurableSet_Ioc
      exact hker.mul hfc
    · -- domination near t₀
      refine eventually_nhdsWithin_of_forall (fun t ht => ?_)
      refine ae_of_all _ (fun x hx => ?_)
      rw [hIoc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hknn : 0 ≤ (1 - x) ^ (α - 1) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hknn]
      exact mul_le_mul_of_nonneg_left (hMle _ (hmaps t ht ⟨hx0, hx1⟩)) hknn
    · -- bound integrable
      exact (rlKernel_intervalIntegrable (a := (0:ℝ)) (t := 1) hα).mul_const M
    · -- continuity in the parameter for a.e. x
      refine ae_of_all _ (fun x hx => ?_)
      rw [hIoc] at hx
      refine ContinuousWithinAt.mul continuousWithinAt_const ?_
      have hmapP : Set.MapsTo (fun t => (t - a) * x + a) (Set.Icc a b) (Set.Icc a b) :=
        fun t ht => memIcc t ht x ⟨hx.1.le, hx.2⟩
      have haff : ContinuousOn (fun t => (t - a) * x + a) (Set.Icc a b) :=
        Continuous.continuousOn (by fun_prop)
      exact ((hf.comp haff hmapP).continuousWithinAt ht₀)
  -- assemble the product
  have hpow : ContinuousOn (fun t => (t - a) ^ α) (Set.Icc a b) :=
    (continuousOn_id.sub continuousOn_const).rpow_const (fun _ _ => Or.inr hα.le)
  have hprod : ContinuousOn
      (fun t => (Real.Gamma α)⁻¹ * ((t - a) ^ α
        * ∫ x in (0:ℝ)..1, (1 - x) ^ (α - 1) * f ((t - a) * x + a))) (Set.Icc a b) :=
    continuousOn_const.mul (hpow.mul hInt)
  exact hprod.congr (fun t ht => rlInt_eq_unitInterval hα ht.1 f)

end HadamardFc
