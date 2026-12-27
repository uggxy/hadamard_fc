import HadamardFc.HadReg
import HadamardFc.HadInversionAC

/-!
# `C¹`-on-`Ioc` regularity of the Φ-shape (non-vacuity ingredient C1)

The Phase-3 fixed-point components have the shape `w = c·(log)^{γ-1} − k·ᴴI¹w + ᴴI^α h`. Their
`δ`-derivative involves `(log t)^{γ-2}`, singular at `t=1`, so `w ∈ C¹(Ioc 1 e)` but not at `1`,
and the transferred derivative `σ ↦ derivWithin w [1,e] (e^σ)·e^σ` is `L¹` on `[0,1]` exactly
because `γ > 1` makes `σ^{γ-2}` integrable. Hence the shape itself is `HadamardAC`.
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

/-- `HasDerivAt` form of the Hadamard FTC `δ(ᴴI¹w)=w`: `D(ᴴI¹w)(t) = w(t)/t` on `Ioo 1 e`. -/
lemma hadInt_one_hasDerivAt {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt (hadInt 1 w) (w t / t) t := by
  intro t ht
  have hcontws : ContinuousOn (fun s => w s / s) (Set.Icc 1 (Real.exp 1)) :=
    hw.div continuousOn_id (fun s hs => by linarith [hs.1])
  have hfun : hadInt 1 w = fun u => ∫ s in (1:ℝ)..u, w s / s := funext (hadInt_one w)
  rw [hfun]
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · exact (hcontws.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hcontws.mono Set.Ioo_subset_Icc_self) t ht
  · exact hcontws.continuousAt (Icc_mem_nhds ht.1 ht.2)

/-- **Shape derivative.** The Φ-shape `w = c·(log)^{γ-1} − k·ᴴI¹w + ᴴI^α h` satisfies
`D w (t) = (c(γ-1)(log t)^{γ-2} − k·w(t) + ᴴI^{α-1}h(t))/t` on `Ioo 1 e`. -/
lemma shape_hasDerivAt {α k c γ : ℝ} (hα : 1 < α) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt w
        ((c * (γ - 1) * (Real.log t) ^ (γ - 2) - k * w t + hadInt (α - 1) h t) / t) t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htne : t ≠ 0 := htpos.ne'
  have hlogne : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht.1)
  have hd1 : HasDerivAt (fun s => c * (Real.log s) ^ (γ - 1))
      (c * (t⁻¹ * (γ - 1) * (Real.log t) ^ ((γ - 1) - 1))) t :=
    ((Real.hasDerivAt_log htne).rpow_const (Or.inl hlogne)).const_mul c
  have hd2 : HasDerivAt (fun s => k * hadInt 1 w s) (k * (w t / t)) t :=
    (hadInt_one_hasDerivAt hw t ht).const_mul k
  have hd3 : HasDerivAt (fun s => hadInt α h s) (hadInt (α - 1) h t / t) t :=
    hadInt_order_hasDerivAt hα hh t ht
  have hw₀d : HasDerivAt (fun s => c * (Real.log s) ^ (γ - 1) - k * hadInt 1 w s + hadInt α h s)
      (c * (t⁻¹ * (γ - 1) * (Real.log t) ^ ((γ - 1) - 1)) - k * (w t / t)
        + hadInt (α - 1) h t / t) t :=
    (hd1.sub hd2).add hd3
  have hwd := hw₀d.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (fun s hs => hform s hs))
  have hval : c * (t⁻¹ * (γ - 1) * (Real.log t) ^ ((γ - 1) - 1)) - k * (w t / t)
      + hadInt (α - 1) h t / t
      = (c * (γ - 1) * (Real.log t) ^ (γ - 2) - k * w t + hadInt (α - 1) h t) / t := by
    rw [show (γ - 1) - 1 = γ - 2 by ring]
    field_simp
  rw [← hval]; exact hwd

/-- Continuity of the shape derivative `(c(γ-1)(log t)^{γ-2} − k·w + ᴴI^{α-1}h)/t` on `Ioc 1 e`. -/
private lemma shape_deriv_continuousOn {α k c γ : ℝ} (hα : 1 < α) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1))) :
    ContinuousOn
      (fun t => (c * (γ - 1) * (Real.log t) ^ (γ - 2) - k * w t + hadInt (α - 1) h t) / t)
      (Set.Ioc 1 (Real.exp 1)) := by
  have h1e' : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr one_pos).le
  have hlogpow : ContinuousOn (fun t => (Real.log t) ^ (γ - 2)) (Set.Ioc 1 (Real.exp 1)) :=
    (Real.continuousOn_log.mono (fun t ht => (show (0:ℝ) < t by linarith [ht.1]).ne')).rpow_const
      (fun t ht => Or.inl (ne_of_gt (Real.log_pos ht.1)))
  have hnum : ContinuousOn
      (fun t => c * (γ - 1) * (Real.log t) ^ (γ - 2) - k * w t + hadInt (α - 1) h t)
      (Set.Ioc 1 (Real.exp 1)) :=
    ((continuousOn_const.mul hlogpow).sub ((hw.mono Set.Ioc_subset_Icc_self).const_mul k)).add
      ((hadInt_continuousOn (by linarith) h1e' hh).mono Set.Ioc_subset_Icc_self)
  exact hnum.div continuousOn_id (fun t ht => by linarith [ht.1])

/-- **(C1)** The Φ-shape is `C¹` on the half-open `Ioc 1 e`. -/
lemma shape_contDiffOn_Ioc {α k c γ : ℝ} (hα : 1 < α) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ContDiffOn ℝ 1 w (Set.Ioc 1 (Real.exp 1)) :=
  (contDiffOn_one_Ioc_of_hasDerivAt (hw.mono Set.Ioc_subset_Icc_self)
    (shape_deriv_continuousOn hα hw hh) (shape_hasDerivAt hα hw hh hform)).1

/-- **(C1, full).** The Φ-shape `w = c·(log)^{γ-1} − k·ᴴI¹w + ᴴI^α h` is `HadamardAC`: continuous on
`[1,e]`, `C¹` on `Ioc 1 e`, and with `L¹` transferred `δ`-derivative (the only singular contribution
is `c(γ-1)σ^{γ-2}`, integrable on `[0,1]` because `γ > 1`). -/
lemma shape_hadamardAC {α k c γ : ℝ} (hα : 1 < α) (hγ : 1 < γ) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    HadamardAC w := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have h1e' : (1 : ℝ) ≤ Real.exp 1 := h1e.le
  refine ⟨hw, shape_contDiffOn_Ioc hα hw hh hform, ?_⟩
  -- explicit `L¹` majorant `Ψ σ = c(γ-1)σ^{γ-2} − k·w(e^σ) + ᴴI^{α-1}h(e^σ)`
  set Ψ : ℝ → ℝ := fun σ =>
    c * (γ - 1) * σ ^ (γ - 2) - k * w (Real.exp σ) + hadInt (α - 1) h (Real.exp σ) with hΨdef
  have hmaps : Set.MapsTo Real.exp (Set.Icc (0:ℝ) 1) (Set.Icc 1 (Real.exp 1)) :=
    fun σ hσ => ⟨Real.one_le_exp hσ.1, Real.exp_le_exp.mpr hσ.2⟩
  have hΨint : IntervalIntegrable Ψ volume 0 1 := by
    have hA : IntervalIntegrable (fun σ => c * (γ - 1) * σ ^ (γ - 2)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 2)).const_mul _
    have hB : IntervalIntegrable (fun σ => k * w (Real.exp σ)) volume 0 1 :=
      ((hw.comp Real.continuous_exp.continuousOn hmaps).const_mul k).intervalIntegrable_of_Icc
        (by norm_num)
    have hC : IntervalIntegrable (fun σ => hadInt (α - 1) h (Real.exp σ)) volume 0 1 :=
      ((hadInt_continuousOn (by linarith) h1e' hh).comp Real.continuous_exp.continuousOn
        hmaps).intervalIntegrable_of_Icc (by norm_num)
    exact (hA.sub hB).add hC
  -- on `Ioo 0 1`, the transferred `δ`-derivative equals `Ψ`
  have hEqOn : Set.EqOn Ψ
      (fun σ => derivWithin w (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
      (Set.uIoo 0 1) := by
    rw [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)]
    intro σ hσ
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσ.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr hσ.2
    have hdAt := shape_hasDerivAt hα hw hh hform (Real.exp σ) ⟨hlo, hhi⟩
    have hene : Real.exp σ ≠ 0 := (Real.exp_pos σ).ne'
    have hdW : derivWithin w (Set.Icc 1 (Real.exp 1)) (Real.exp σ) =
        (c * (γ - 1) * (Real.log (Real.exp σ)) ^ (γ - 2) - k * w (Real.exp σ)
          + hadInt (α - 1) h (Real.exp σ)) / Real.exp σ := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hlo hhi), hdAt.deriv]
    show c * (γ - 1) * σ ^ (γ - 2) - k * w (Real.exp σ) + hadInt (α - 1) h (Real.exp σ)
        = derivWithin w (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ
    rw [hdW, Real.log_exp]
    field_simp
  exact hΨint.congr_uIoo hEqOn

end HadamardFc
