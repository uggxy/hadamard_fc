import HadamardFc.HadLemma31
import HadamardFc.HadInversionAC
import HadamardFc.HadReg

/-!
# Lemma 3.1 `⟸` with absolutely-continuous forcing (`lemma31_mpr_ac`)

The Phase 5.3a `lemma31_mpr` needs `C¹` forcing (`h₁,h₂ ∈ C¹[1,e]`). For non-vacuity (5.3b) the
forcing `h = f(·,u,v)` is only `HadamardAC` (continuous on `[1,e]`, `C¹` on `Ioc 1 e`, `δ`-derivative
`L¹`). This file re-runs the generic `⟸` core with `HadamardAC` forcing, reusing the singular-
integrand machinery (`rlInt_hasDerivAt_caputo_ac`, N1/N2/N3, the L¹ semigroup) through the AC
atoms `hadInt_oneSubκ_hasDerivAt_ac` / `eulerδ_hadInt_oneSubκ_*_ac` and `hadInt_eulerδ_inv_ac`.
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

/-- **`HasDerivAt` for `ᴴI^{1−κ}h`, AC forcing.** AC analogue of `hadInt_oneSubκ_hasDerivAt`;
same statement, `rlInt_hasDerivAt_caputo_ac` + `HadamardAC.comp_exp`. -/
lemma hadInt_oneSubκ_hasDerivAt_ac {κ : ℝ} (hκ1 : κ < 1) {h : ℝ → ℝ} (hh : HadamardAC h) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt (hadInt (1 - κ) h)
        ((rlInt 0 (1 - κ) (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
            (Real.log t) + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) / t) t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hτmem : Real.log t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.log_pos ht.1, by rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2⟩
  obtain ⟨hGcont, hGderiv, hG'cont, hG'int⟩ := hh.comp_exp
  have hcap := rlInt_hasDerivAt_caputo_ac hκ1 hGcont hGderiv hG'cont hG'int (Real.log t) hτmem
  have hbridge := hadInt_comp_log_hasDerivAt hτmem.1 hcap
  rw [Real.exp_log htpos, Real.exp_zero] at hbridge
  exact hbridge

/-- **Caputo value of `δ(ᴴI^{1−κ}h)`, AC forcing.** -/
lemma eulerδ_hadInt_oneSubκ_value_ac {κ : ℝ} (hκ1 : κ < 1) {h : ℝ → ℝ} (hh : HadamardAC h) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt (1 - κ) h) t
        = rlInt 0 (1 - κ) (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
            (Real.log t) + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ) := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hhd := hadInt_oneSubκ_hasDerivAt_ac hκ1 hh t ht
  unfold eulerδ
  rw [hhd.deriv, mul_div_assoc', mul_comm t, mul_div_assoc, div_self htpos.ne', mul_one]

/-- **Integrability of the singular `δ(ᴴI^{1−κ}h)` term, AC forcing.** AC analogue of
`eulerδ_hadInt_oneSubκ_kernel_integrable`; the continuous part uses the product-integrability
atom `rlInt_kernel_mul_intervalIntegrable` (N3) in place of `rlInt_continuousOn`. -/
lemma eulerδ_hadInt_oneSubκ_kernel_integrable_ac {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {h : ℝ → ℝ}
    (hh : HadamardAC h) {t : ℝ} (ht : t ∈ Set.Ioo 1 (Real.exp 1)) :
    IntervalIntegrable
      (fun σ => (Real.log t - σ) ^ (κ - 1) * eulerδ (hadInt (1 - κ) h) (Real.exp σ))
      volume 0 (Real.log t) := by
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hτ0 : (0 : ℝ) < Real.log t := Real.log_pos ht.1
  have hτ1 : Real.log t ≤ 1 := by rw [← Real.log_exp 1]; exact Real.log_le_log htpos ht.2.le
  have hlogt1 : Real.log t < 1 := by rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  obtain ⟨_, _, hG'cont, hG'int⟩ := hh.comp_exp
  set G' := fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ with hG'def
  have hint_w : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1) * rlInt 0 (1 - κ) G' σ)
      volume 0 (Real.log t) :=
    rlInt_kernel_mul_intervalIntegrable hβ hκ0 hG'cont hG'int hτ0 hlogt1
  have hint_p : IntervalIntegrable
      (fun σ => (Real.log t - σ) ^ (κ - 1) * (h 1 * σ ^ (-κ) / Real.Gamma (1 - κ)))
      volume 0 (Real.log t) := by
    have heq : (fun σ => (Real.log t - σ) ^ (κ - 1) * (h 1 * σ ^ (-κ) / Real.Gamma (1 - κ)))
        = fun σ => h 1 / Real.Gamma (1 - κ) * ((Real.log t - σ) ^ (κ - 1) * σ ^ (-κ)) := by
      funext σ; ring
    rw [heq]; exact (betaKernel_intervalIntegrable hκ0 hκ1 hτ0).const_mul _
  have hcombined : IntervalIntegrable
      (fun σ => (Real.log t - σ) ^ (κ - 1) * rlInt 0 (1 - κ) G' σ
        + (Real.log t - σ) ^ (κ - 1) * (h 1 * σ ^ (-κ) / Real.Gamma (1 - κ)))
      volume 0 (Real.log t) := hint_w.add hint_p
  refine hcombined.congr_uIoo ?_
  rw [Set.uIoo_of_le hτ0.le]
  intro σ hσ
  dsimp only
  have hσe : Real.exp σ ∈ Set.Ioo 1 (Real.exp 1) :=
    ⟨Real.one_lt_exp_iff.mpr hσ.1, Real.exp_lt_exp.mpr (lt_of_lt_of_le hσ.2 hτ1)⟩
  rw [eulerδ_hadInt_oneSubκ_value_ac hκ1 hh (Real.exp σ) hσe, Real.log_exp, ← hG'def]
  ring

/-- **(D2, generic, AC forcing)** AC analogue of `eulerδ_eulerδ_hadInt_p_logform`. -/
lemma eulerδ_eulerδ_hadInt_p_logform_ac {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) (hκ1 : β * (2 - α) < 1) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : HadamardAC h)
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) w)) t
        = -k * eulerδ (hadInt ((2 - α) * (1 - β)) w) t
          + eulerδ (hadInt (1 - β * (2 - α)) h) t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htne : t ≠ 0 := htpos.ne'
  set p := (2 - α) * (1 - β) with hpdef
  set κ := β * (2 - α) with hκdef
  have hord : p + α - 1 = 1 - κ := by rw [hpdef, hκdef]; ring
  have hK1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      hadInt p w s
        = c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s := by
    intro s hs
    have hcongr : hadInt p w s
        = hadInt p (fun x => c * (Real.log x) ^ (γ - 1) - k * hadInt 1 w x + hadInt α h x) s :=
      hadInt_congr_Ioo hs.1.le (fun x hx => hform x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2.le⟩)
    rw [hcongr, hadInt_p_logform hγeq hγ1 hα hp hw hh.1 s hs]
  set w₀ := fun s => c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s
    with hw₀def
  have hμ : 1 < p + α := by linarith
  have hd1 : HasDerivAt (fun s => c * Real.Gamma γ * Real.log s) (c * Real.Gamma γ * t⁻¹) t :=
    (Real.hasDerivAt_log htne).const_mul _
  have hd2 : HasDerivAt (fun s => k * hadInt (p + 1) w s) (k * (hadInt p w t / t)) t :=
    HasDerivAt.const_mul k (hadInt_succ_hasDerivAt hp hw t ht)
  have hd3 : HasDerivAt (fun s => hadInt (p + α) h s) (hadInt (p + α - 1) h t / t) t :=
    hadInt_order_hasDerivAt hμ hh.1 t ht
  have hw₀d : HasDerivAt w₀
      (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t) t :=
    (hd1.sub hd2).add hd3
  set e₃ := (rlInt 0 (1 - κ) (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ)
      * Real.exp σ) (Real.log t) + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) / t with he₃def
  have hDh : HasDerivAt (hadInt (1 - κ) h) e₃ t := hadInt_oneSubκ_hasDerivAt_ac hκ1 hh t ht
  have hD1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt p w) s = c * Real.Gamma γ - k * w₀ s + hadInt (1 - κ) h s := by
    intro s hs
    rw [eulerδ_hadInt_p_logform hγeq hγ1 hα hp hw hh.1 hform s hs, hord, hK1 s hs]
  set D1w₀ := fun s => c * Real.Gamma γ - k * w₀ s + hadInt (1 - κ) h s with hD1w₀def
  have hδδ : eulerδ (eulerδ (hadInt p w)) t = eulerδ D1w₀ t := eulerδ_congr_Ioo hD1 t ht
  have hD1w₀d : HasDerivAt D1w₀
      (0 - k * (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t)
        + hadInt (p + α - 1) h t / t) + e₃) t :=
    ((hasDerivAt_const t (c * Real.Gamma γ)).sub (hw₀d.const_mul k)).add hDh
  have he1 : eulerδ (hadInt p w) t
      = t * (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t) := by
    rw [eulerδ_congr_Ioo hK1 t ht]
    show t * deriv w₀ t = _
    rw [hw₀d.deriv]
  have he2 : eulerδ (hadInt (1 - κ) h) t = t * e₃ := by
    show t * deriv (hadInt (1 - κ) h) t = t * e₃
    rw [hDh.deriv]
  rw [hδδ]
  show t * deriv D1w₀ t = _
  rw [hD1w₀d.deriv, he1, he2]
  ring

/-- **(ODE, generic `⟸`, AC forcing)** `seqD w = h` on `Ioo 1 e` for a shape `w` and `HadamardAC h`. -/
lemma seqD_eq_of_logform_ac {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) (hκ0 : 0 < β * (2 - α)) (hκ1 : β * (2 - α) < 1)
    {w h : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1)))
    (hh : HadamardAC h)
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD α β k w t = h t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have ht1 : (1 : ℝ) ≤ t := ht.1.le
  have hτ0 : (0 : ℝ) < Real.log t := Real.log_pos ht.1
  have h1e : (1 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hte : t ≤ Real.exp 1 := ht.2.le
  set p := (2 - α) * (1 - β) with hpdef
  set κ := β * (2 - α) with hκdef
  have hord : p + α - 1 = 1 - κ := by rw [hpdef, hκdef]; ring
  have hD1cont : ContinuousOn (fun s => c * Real.Gamma γ - k * hadInt p w s
      + hadInt (1 - κ) h s) (Set.Icc 1 (Real.exp 1)) :=
    ((continuousOn_const.sub ((hadInt_continuousOn hp h1e hw).const_mul k)).add
      (hadInt_continuousOn (by rw [hκdef]; linarith) h1e hh.1))
  have hD1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt p w) s = c * Real.Gamma γ - k * hadInt p w s + hadInt (1 - κ) h s := by
    intro s hs
    rw [eulerδ_hadInt_p_logform hγeq hγ1 hα hp hw hh.1 hform s hs, hord]
  have hD2 := eulerδ_eulerδ_hadInt_p_logform_ac hγeq hγ1 hα hp hκ1 hw hh hform
  unfold seqD hhD2 hhD1
  rw [hadInt_congr_Ioo ht1 (fun s hs => hD2 s ⟨hs.1, lt_of_lt_of_le hs.2 hte⟩)]
  have hf : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1)
      * ((fun s => -k * eulerδ (hadInt p w) s) (Real.exp σ))) volume 0 (Real.log t) := by
    have hmaps : Set.MapsTo Real.exp (Set.Icc 0 (Real.log t)) (Set.Icc 1 (Real.exp 1)) :=
      fun σ hσ => ⟨Real.one_le_exp hσ.1, by
        calc Real.exp σ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hσ.2
          _ = t := Real.exp_log htpos
          _ ≤ Real.exp 1 := hte⟩
    have hGcont : ContinuousOn (fun σ => -k * (c * Real.Gamma γ - k * hadInt p w (Real.exp σ)
        + hadInt (1 - κ) h (Real.exp σ))) (Set.Icc 0 (Real.log t)) :=
      (hD1cont.comp Real.continuous_exp.continuousOn hmaps).const_mul (-k)
    have hbase : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1)
        * (-k * (c * Real.Gamma γ - k * hadInt p w (Real.exp σ)
          + hadInt (1 - κ) h (Real.exp σ)))) volume 0 (Real.log t) :=
      (rlKernel_intervalIntegrable hκ0).mul_continuousOn (by
        rw [Set.uIcc_of_le hτ0.le]; exact hGcont)
    refine hbase.congr_uIoo ?_
    rw [Set.uIoo_of_le hτ0.le]
    intro σ hσ
    have hσe : Real.exp σ ∈ Set.Ioo 1 (Real.exp 1) :=
      ⟨Real.one_lt_exp_iff.mpr hσ.1,
        Real.exp_lt_exp.mpr (lt_of_lt_of_le hσ.2 (by
          rw [← Real.log_exp 1]; exact Real.log_le_log htpos hte))⟩
    dsimp only
    rw [hD1 (Real.exp σ) hσe]
  have hg : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1)
      * ((fun s => eulerδ (hadInt (1 - κ) h) s) (Real.exp σ))) volume 0 (Real.log t) :=
    eulerδ_hadInt_oneSubκ_kernel_integrable_ac hκ0 hκ1 hh ht
  have hsplit : hadInt κ (fun s => -k * eulerδ (hadInt p w) s + eulerδ (hadInt (1 - κ) h) s) t
      = hadInt κ (fun s => -k * eulerδ (hadInt p w) s) t
        + hadInt κ (fun s => eulerδ (hadInt (1 - κ) h) s) t := hadInt_add_of_int ht1 hf hg
  rw [hsplit, hadInt_const_mul (-k) (fun s => eulerδ (hadInt p w) s) ht1,
      hadInt_eulerδ_inv_ac hκ0 hκ1 hh t ht]
  ring

/-- **Continuity of `δ(ᴴI^{1−κ}h)` on `(1,e]`, AC forcing.** AC analogue of
`oneSubκ_caputoDeriv_continuousOn_Ioc`; uses `rlInt_continuousOn_Ioc` (singular `L¹` integrand,
continuous up to the top endpoint) in place of `rlInt_continuousOn`. -/
lemma oneSubκ_caputoDeriv_continuousOn_Ioc_ac {κ : ℝ} (hκ1 : κ < 1) {h : ℝ → ℝ} (hh : HadamardAC h) :
    ContinuousOn (fun t => (rlInt 0 (1 - κ)
        (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t)
        + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) / t) (Set.Ioc 1 (Real.exp 1)) := by
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  obtain ⟨_, _, hG'cont, hG'int⟩ := hh.comp_exp
  have hlogne : ∀ t ∈ Set.Ioc 1 (Real.exp 1), Real.log t ≠ 0 :=
    fun t ht => (Real.log_pos ht.1).ne'
  have hlogmaps : Set.MapsTo Real.log (Set.Ioc 1 (Real.exp 1)) (Set.Ioc 0 1) :=
    fun t ht => ⟨Real.log_pos ht.1, by
      rw [← Real.log_exp 1]; exact Real.log_le_log (by linarith [ht.1]) ht.2⟩
  have hlogcont : ContinuousOn Real.log (Set.Ioc 1 (Real.exp 1)) :=
    Real.continuousOn_log.mono (fun t ht => (show (0 : ℝ) < t by linarith [ht.1]).ne')
  have hrl : ContinuousOn (fun t => rlInt 0 (1 - κ)
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t))
      (Set.Ioc 1 (Real.exp 1)) :=
    (rlInt_continuousOn_Ioc hβ hG'cont hG'int).comp hlogcont hlogmaps
  have hpow : ContinuousOn (fun t => (Real.log t) ^ (-κ)) (Set.Ioc 1 (Real.exp 1)) :=
    hlogcont.rpow_const (fun t ht => Or.inl (hlogne t ht))
  have hnum : ContinuousOn (fun t => rlInt 0 (1 - κ)
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t)
      + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) (Set.Ioc 1 (Real.exp 1)) :=
    hrl.add ((hpow.const_mul (h 1)).div_const _)
  exact hnum.div continuousOn_id (fun t ht => by linarith [ht.1])

/-- **(HilferReg, generic `⟸`, AC forcing)** AC analogue of `hilferReg_of_logform`. -/
lemma hilferReg_of_logform_ac {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) (hκ1 : β * (2 - α) < 1)
    {w h : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1)))
    (hh : HadamardAC h)
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    HilferReg α β w := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have h1e' : (1 : ℝ) ≤ Real.exp 1 := h1e.le
  have hβ : (0 : ℝ) < 1 - β * (2 - α) := by linarith
  set N := fun t => c * Real.Gamma γ - k * hadInt ((2 - α) * (1 - β)) w t
      + hadInt (1 - β * (2 - α)) h t with hNdef
  set f' := fun t => N t / t with hf'def
  set e₃ := fun t => (rlInt 0 (1 - β * (2 - α))
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t)
      + h 1 * (Real.log t) ^ (-(β * (2 - α))) / Real.Gamma (1 - β * (2 - α))) / t with he₃def
  have hH1 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt (hadInt ((2 - α) * (1 - β)) w) (f' t) t :=
    hadInt_p_logform_hasDerivAt hγeq hγ1 hα hp hw hh.1 hform
  have hDh : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt (hadInt (1 - β * (2 - α)) h) (e₃ t) t :=
    fun t ht => hadInt_oneSubκ_hasDerivAt_ac hκ1 hh t ht
  have hpw_Icc : ContinuousOn (hadInt ((2 - α) * (1 - β)) w) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn hp h1e' hw
  have hN_Icc : ContinuousOn N (Set.Icc 1 (Real.exp 1)) :=
    (continuousOn_const.sub (hpw_Icc.const_mul k)).add
      (hadInt_continuousOn hβ h1e' hh.1)
  have hf'_Icc : ContinuousOn f' (Set.Icc 1 (Real.exp 1)) :=
    hN_Icc.div continuousOn_id (fun t ht => by linarith [ht.1])
  have he₃_Ioc : ContinuousOn e₃ (Set.Ioc 1 (Real.exp 1)) :=
    oneSubκ_caputoDeriv_continuousOn_Ioc_ac hκ1 hh
  have hN' : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt N (0 - k * f' t + e₃ t) t :=
    fun t ht => ((hasDerivAt_const t (c * Real.Gamma γ)).sub ((hH1 t ht).const_mul k)).add (hDh t ht)
  set f'' := fun t => ((0 - k * f' t + e₃ t) * t - N t * 1) / t ^ 2 with hf''def
  have hf'd : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt f' (f'' t) t :=
    fun t ht => (hN' t ht).div (hasDerivAt_id t) (by linarith [ht.1] : t ≠ 0)
  have hf''_Ioc : ContinuousOn f'' (Set.Ioc 1 (Real.exp 1)) := by
    have hnum : ContinuousOn (fun t => (0 - k * f' t + e₃ t) * t - N t * 1) (Set.Ioc 1 (Real.exp 1)) :=
      (((continuousOn_const.sub ((hf'_Icc.mono Set.Ioc_subset_Icc_self).const_mul k)).add
        he₃_Ioc).mul continuousOn_id).sub ((hN_Icc.mono Set.Ioc_subset_Icc_self).mul continuousOn_const)
    exact hnum.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
  refine ⟨(contDiffOn_one_Icc_of_hasDerivAt hpw_Icc hf'_Icc hH1).1,
    contDiffOn_two_Ioc_of_hasDerivAt (hpw_Icc.mono Set.Ioc_subset_Icc_self)
      (hf'_Icc.mono Set.Ioc_subset_Icc_self) hf''_Ioc hH1 hf'd⟩

namespace BVPData

variable (P : BVPData)

/-- **(ODE `⟸`, component 1, AC forcing)** `seqD α₁ β₁ k₁ u = h₁` on `Ioo 1 e` when `u = Φ₁`. -/
lemma seqD_Φ₁_eq_ac (hp : 0 < (2 - P.α₁) * (1 - P.β₁)) (hκ0 : 0 < P.β₁ * (2 - P.α₁))
    (hκ1 : P.β₁ * (2 - P.α₁) < 1) {u v h₁ h₂ : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1))) (hh₁ : HadamardAC h₁)
    (hfix : ∀ x ∈ Set.Icc 1 (Real.exp 1), u x = P.Φ₁ u v h₁ h₂ x) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD P.α₁ P.β₁ P.k₁ u t = h₁ t := by
  refine seqD_eq_of_logform_ac (c := (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂) / P.Δ)
    (rfl : P.γ₁ = P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁) P.one_le_γ₁ P.hα₁.1 hp hκ0 hκ1 hu hh₁ ?_
  intro t ht
  rw [hfix t ⟨ht.1.le, ht.2.le⟩]
  unfold BVPData.Φ₁
  ring

/-- **(ODE `⟸`, component 2, AC forcing)** `seqD α₂ β₂ k₂ v = h₂` on `Ioo 1 e` when `v = Φ₂`. -/
lemma seqD_Φ₂_eq_ac (hp : 0 < (2 - P.α₂) * (1 - P.β₂)) (hκ0 : 0 < P.β₂ * (2 - P.α₂))
    (hκ1 : P.β₂ * (2 - P.α₂) < 1) {u v h₁ h₂ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1))) (hh₂ : HadamardAC h₂)
    (hfix : ∀ x ∈ Set.Icc 1 (Real.exp 1), v x = P.Φ₂ u v h₁ h₂ x) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD P.α₂ P.β₂ P.k₂ v t = h₂ t := by
  refine seqD_eq_of_logform_ac (c := (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂) / P.Δ)
    (rfl : P.γ₂ = P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂) P.one_le_γ₂ P.hα₂.1 hp hκ0 hκ1 hv hh₂ ?_
  intro t ht
  rw [hfix t ⟨ht.1.le, ht.2.le⟩]
  unfold BVPData.Φ₂
  ring

/-- **Lemma 3.1, direction `⟸`, AC forcing (`lemma31_mpr_ac`).** The `HadamardAC`-forcing analogue
of `lemma31_mpr`: a fixed point of the factored integral equations with `HadamardAC` forcing solves
the BVP and has the sharp Hilfer regularity. This is the form the Phase-3 fixed point satisfies. -/
theorem lemma31_mpr_ac (hΔ : P.Δ ≠ 0)
    (hκ₁ : 0 < P.β₁ * (2 - P.α₁)) (hγ₁ : 0 < (2 - P.α₁) * (1 - P.β₁))
    (hκ₂ : 0 < P.β₂ * (2 - P.α₂)) (hγ₂ : 0 < (2 - P.α₂) * (1 - P.β₂))
    {h₁ h₂ u v : ℝ → ℝ}
    (hh₁ : HadamardAC h₁) (hh₂ : HadamardAC h₂)
    (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hvcont : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hu : ∀ t ∈ Set.Icc 1 (Real.exp 1), u t = P.Φ₁ u v h₁ h₂ t)
    (hv : ∀ t ∈ Set.Icc 1 (Real.exp 1), v t = P.Φ₂ u v h₁ h₂ t) :
    P.SolvesBVP h₁ h₂ u v ∧ HilferReg P.α₁ P.β₁ u ∧ HilferReg P.α₂ P.β₂ v := by
  have hκ1lt : P.β₁ * (2 - P.α₁) < 1 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - P.β₁ by linarith [P.hβ₁.2])
      (show (0:ℝ) ≤ 2 - P.α₁ by linarith [P.hα₁.2]), P.hα₁.1]
  have hκ2lt : P.β₂ * (2 - P.α₂) < 1 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - P.β₂ by linarith [P.hβ₂.2])
      (show (0:ℝ) ≤ 2 - P.α₂ by linarith [P.hα₂.2]), P.hα₂.1]
  have hformU : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      u t = (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂) / P.Δ * (Real.log t) ^ (P.γ₁ - 1)
        - P.k₁ * hadInt 1 u t + hadInt P.α₁ h₁ t := by
    intro t ht; rw [hu t ⟨ht.1.le, ht.2.le⟩]; unfold BVPData.Φ₁; ring
  have hformV : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      v t = (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂) / P.Δ * (Real.log t) ^ (P.γ₂ - 1)
        - P.k₂ * hadInt 1 v t + hadInt P.α₂ h₂ t := by
    intro t ht; rw [hv t ⟨ht.1.le, ht.2.le⟩]; unfold BVPData.Φ₂; ring
  obtain ⟨hu1, hue, hv1, hve⟩ := P.boundary_of_phi hΔ hucont hvcont hu hv
  refine ⟨⟨P.seqD_Φ₁_eq_ac hγ₁ hκ₁ hκ1lt hucont hh₁ hu,
      P.seqD_Φ₂_eq_ac hγ₂ hκ₂ hκ2lt hvcont hh₂ hv, hu1, hv1, hue, hve⟩, ?_, ?_⟩
  · exact hilferReg_of_logform_ac (rfl : P.γ₁ = P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁)
      P.one_le_γ₁ P.hα₁.1 hγ₁ hκ1lt hucont hh₁ hformU
  · exact hilferReg_of_logform_ac (rfl : P.γ₂ = P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂)
      P.one_le_γ₂ P.hα₂.1 hγ₂ hκ2lt hvcont hh₂ hformV

end BVPData

end HadamardFc
