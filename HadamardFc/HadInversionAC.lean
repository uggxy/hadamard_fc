import HadamardFc.HadInversion
import HadamardFc.RLContInt
import HadamardFc.RLSemigroupAC

/-!
# AC version of the Caputo/Leibniz derivative of `I^{1-κ}G`

The C¹ ingredient `rlInt_hasDerivAt_caputo` assumed the derivative `G'` continuous on the *closed*
interval `[0,T]`. For the `⟸`/non-vacuity direction the forcing's derivative is singular at the
base point, so `G'` is only continuous on `Ioc 0 T` and merely `L¹` on `[0,T]`. The derivative
formula still holds on the open interval, using the two RLContInt atoms
(`rlInt_continuousAt_Ioo_of_int` for continuity of `w := I^{1-κ}G'`, and
`rlInt_intervalIntegrable_of_int` for its local integrability) exactly where the C¹ proof used
`rlInt_continuousOn`.
-/

namespace HadamardFc

open scoped Real
open MeasureTheory Set

/-- **Ingredient (a), absolutely-continuous version.** For `G` with derivative `G'` continuous on
the *half-open* `Ioc 0 T` (singular at the base point) and integrable on `[0,T]`, the
Riemann–Liouville integral of order `1-κ` is differentiable on the open interval with the Caputo
derivative `D(I^{1-κ}G)(σ) = I^{1-κ}G'(σ) + G(0)·σ^{-κ}/Γ(1-κ)`. Same proof skeleton as the C¹
`rlInt_hasDerivAt_caputo`; the continuity and integrability of `w = I^{1-κ}G'` come from the
singular-integrand atoms `rlInt_continuousAt_Ioo_of_int` / `rlInt_intervalIntegrable_of_int`. -/
lemma rlInt_hasDerivAt_caputo_ac {G G' : ℝ → ℝ} {κ T : ℝ} (hκ1 : κ < 1)
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    (hGderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) T, HasDerivAt G (G' σ) σ)
    (hG'cont : ContinuousOn G' (Set.Ioc 0 T))
    (hG'int : IntervalIntegrable G' volume 0 T) :
    ∀ σ ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (rlInt 0 (1 - κ) G)
        (rlInt 0 (1 - κ) G' σ + G 0 * σ ^ (-κ) / Real.Gamma (1 - κ)) σ := by
  intro σ hσ
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  have hσ0 : 0 < σ := hσ.1
  have hσT : σ < T := hσ.2
  have hT0 : (0 : ℝ) < T := lt_trans hσ0 hσT
  have hΓ1 : Real.Gamma (1 - κ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  -- `w = I^{1-κ}G'`: continuous on the open interval (N1) and locally integrable (N2)
  have hwcontIoo : ContinuousOn (rlInt 0 (1 - κ) G') (Set.Ioo 0 T) :=
    fun x hx => (rlInt_continuousAt_Ioo_of_int hβ hG'cont hG'int hx).continuousWithinAt
  set w := rlInt 0 (1 - κ) G' with hw
  have hmemU : Set.Ioo (0 : ℝ) T ∈ nhds σ := isOpen_Ioo.mem_nhds hσ
  -- Caputo split on `Ioo 0 T`
  have hsplit : ∀ ρ ∈ Set.Ioo (0 : ℝ) T,
      rlInt 0 (1 - κ) G ρ
        = G 0 * ρ ^ (1 - κ) / Real.Gamma (2 - κ) + rlInt 0 (2 - κ) G' ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hρT : ρ ≤ T := hρ.2.le
    have hGcontρ : ContinuousOn G (Set.Icc 0 ρ) := hGcont.mono (Set.Icc_subset_Icc le_rfl hρT)
    have hGderivρ : ∀ x ∈ Set.Ioo (0 : ℝ) ρ, HasDerivAt G (deriv G x) x := by
      intro x hx
      have hxT : x ∈ Set.Ioo (0 : ℝ) T := ⟨hx.1, lt_of_lt_of_le hx.2 hρT⟩
      rw [(hGderiv x hxT).deriv]; exact hGderiv x hxT
    have hG'intρ : IntervalIntegrable (deriv G) volume 0 ρ := by
      have hbase : IntervalIntegrable G' volume 0 ρ :=
        hG'int.mono_set (by rw [Set.uIcc_of_le hρ0.le, Set.uIcc_of_le hT0.le]
                            exact Set.Icc_subset_Icc le_rfl hρT)
      refine hbase.congr_ae ?_
      rw [Set.uIoc_of_le hρ0.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ((hGderiv s ⟨hs.1, lt_of_le_of_lt hs.2 hρ.2⟩).deriv).symm
    rw [rlInt_sub_split hκ1 hρ0 hGcontρ hGderivρ hG'intρ]
    congr 1
    exact rlInt_congr_Ioo hρ0.le
      (fun x hx => (hGderiv x ⟨hx.1, lt_of_lt_of_le hx.2 hρT⟩).deriv)
  -- derivative of the power term
  have hP1 : HasDerivAt (fun ρ => G 0 * ρ ^ (1 - κ) / Real.Gamma (2 - κ))
      (G 0 * σ ^ (-κ) / Real.Gamma (1 - κ)) σ := by
    have hpow : HasDerivAt (fun ρ : ℝ => ρ ^ (1 - κ)) ((1 - κ) * σ ^ ((1 - κ) - 1)) σ :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hσ0))
    have hΓrec : Real.Gamma (2 - κ) = (1 - κ) * Real.Gamma (1 - κ) := by
      rw [show (2 : ℝ) - κ = (1 - κ) + 1 by ring, Real.Gamma_add_one hβ.ne']
    have hval : G 0 * ((1 - κ) * σ ^ ((1 - κ) - 1)) / Real.Gamma (2 - κ)
        = G 0 * σ ^ (-κ) / Real.Gamma (1 - κ) := by
      rw [show (1 - κ) - 1 = -κ by ring, hΓrec]
      field_simp
    rw [← hval]
    exact (hpow.const_mul (G 0)).div_const (Real.Gamma (2 - κ))
  -- derivative of the `I^{2-κ}G'` term via the FTC
  have hF2 : HasDerivAt (fun ρ => rlInt 0 (2 - κ) G' ρ) (w σ) σ := by
    have hFTC : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, w s) (w σ) σ := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact rlInt_intervalIntegrable_of_int hβ hG'int hσ0 hσT.le
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hwcontIoo σ hσ
      · exact (rlInt_continuousAt_Ioo_of_int hβ hG'cont hG'int hσ)
    refine hFTC.congr_of_eventuallyEq ?_
    filter_upwards [hmemU] with ρ hρ
    have hsg := rlInt_one_semigroup_int' hβ hρ.1.le
      (hG'int.mono_set (by rw [Set.uIcc_of_le hρ.1.le, Set.uIcc_of_le hT0.le]
                           exact Set.Icc_subset_Icc le_rfl hρ.2.le))
    rw [show (1 : ℝ) + (1 - κ) = 2 - κ by ring] at hsg
    rw [← rlInt_one, hw, hsg]
  -- assemble
  have hfin := (hP1.add hF2).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmemU hsplit)
  have hrw : G 0 * σ ^ (-κ) / Real.Gamma (1 - κ) + w σ
      = w σ + G 0 * σ ^ (-κ) / Real.Gamma (1 - κ) := by ring
  rw [hrw] at hfin
  exact hfin

/-- **RL fractional FTC, AC version.** For `G` with `G'` continuous on `Ioc 0 T` (singular at `0`)
and `L¹` on `[0,T]`, and `τ ∈ Ioo 0 T`, `I^κ (D I^{1-κ} G) (τ) = G τ`. Mirror of `rlInt_frac_inv_C1`:
the Caputo step is `rlInt_hasDerivAt_caputo_ac`, `hint_w` is the product-integrability atom `N3`,
and `hcap` uses the L¹ fractional semigroup `rlInt_frac_semigroup_oneSum`. -/
lemma rlInt_frac_inv_ac {G G' : ℝ → ℝ} {κ T τ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    (hGderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) T, HasDerivAt G (G' σ) σ)
    (hG'cont : ContinuousOn G' (Set.Ioc 0 T))
    (hG'int : IntervalIntegrable G' volume 0 T) :
    rlInt 0 κ (fun σ => deriv (rlInt 0 (1 - κ) G) σ) τ = G τ := by
  obtain ⟨hτ0, hτT⟩ := hτ
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  have hΓ1 : Real.Gamma (1 - κ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have caputo := rlInt_hasDerivAt_caputo_ac hκ1 hGcont hGderiv hG'cont hG'int
  have hG'intτ : IntervalIntegrable G' volume 0 τ :=
    hG'int.mono_set (by rw [Set.uIcc_of_le hτ0.le, Set.uIcc_of_le (by linarith : (0:ℝ) ≤ T)]
                        exact Set.Icc_subset_Icc le_rfl hτT.le)
  -- replace the derivative by the Caputo closed form on `Ioo 0 τ`
  have hstep : rlInt 0 κ (fun σ => deriv (rlInt 0 (1 - κ) G) σ) τ
      = rlInt 0 κ (fun σ => rlInt 0 (1 - κ) G' σ + G 0 / Real.Gamma (1 - κ) * σ ^ (-κ)) τ := by
    refine rlInt_congr_Ioo hτ0.le (fun σ hσ => ?_)
    rw [(caputo σ ⟨hσ.1, lt_trans hσ.2 hτT⟩).deriv]; ring
  -- integrabilities for the split
  have hint_w : IntervalIntegrable
      (fun σ => (τ - σ) ^ (κ - 1) * rlInt 0 (1 - κ) G' σ) volume 0 τ :=
    rlInt_kernel_mul_intervalIntegrable hβ hκ0 hG'cont hG'int hτ0 hτT
  have hint_p : IntervalIntegrable
      (fun σ => (τ - σ) ^ (κ - 1) * (G 0 / Real.Gamma (1 - κ) * σ ^ (-κ))) volume 0 τ := by
    have heq : (fun σ => (τ - σ) ^ (κ - 1) * (G 0 / Real.Gamma (1 - κ) * σ ^ (-κ)))
        = fun σ => G 0 / Real.Gamma (1 - κ) * ((τ - σ) ^ (κ - 1) * σ ^ (-κ)) := by
      funext σ; ring
    rw [heq]; exact (betaKernel_intervalIntegrable hκ0 hκ1 hτ0).const_mul _
  -- the two pieces
  have hcap : rlInt 0 κ (rlInt 0 (1 - κ) G') τ = G τ - G 0 := by
    rw [rlInt_frac_semigroup_oneSum hκ0 hκ1 hτ0 hG'intτ, rlInt_one]
    have hGcontτ : ContinuousOn G (Set.Icc 0 τ) := hGcont.mono (Set.Icc_subset_Icc le_rfl hτT.le)
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) τ, HasDerivWithinAt G (G' x) (Set.Ioi x) x :=
      fun x hx => (hGderiv x ⟨hx.1, lt_trans hx.2 hτT⟩).hasDerivWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ0.le hGcontτ hderiv hG'intτ
  have hconst : rlInt 0 κ (fun σ => G 0 / Real.Gamma (1 - κ) * σ ^ (-κ)) τ = G 0 := by
    rw [rlInt_const_mul, rlInt_rpow_neg hκ0 hκ1 hτ0, div_mul_cancel₀ (G 0) hΓ1]
  rw [hstep, rlInt_add_of_int hint_w hint_p, hcap, hconst]
  ring

/-- **Absolutely-continuous forcing class.** `h` is continuous on `[1,e]`, `C¹` on the half-open
`Ioc 1 e` (its `δ`-derivative may blow up at `t=1`), and its transferred derivative
`σ ↦ derivWithin h [1,e] (e^σ)·e^σ` is integrable on `[0,1]`. This is the class the Phase-3
fixed-point forcing `f(·,u,v)` lands in (continuous, but with `u′∼(log t)^{γ-2}` singular at `1`). -/
def HadamardAC (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Set.Icc 1 (Real.exp 1)) ∧
  ContDiffOn ℝ 1 h (Set.Ioc 1 (Real.exp 1)) ∧
  IntervalIntegrable
    (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) volume 0 1

/-- A `C¹`-on-`[1,e]` forcing is `HadamardAC` (so the AC atoms strictly generalize the `C¹` ones). -/
lemma HadamardAC.of_contDiffOn {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) :
    HadamardAC h := by
  obtain ⟨hGcont, _, hG'cont⟩ := contDiffOn_one_comp_exp hh
  refine ⟨hh.continuousOn, hh.mono Set.Ioc_subset_Icc_self, ?_⟩
  exact (hG'cont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc
    (by norm_num)

/-- **`HadamardAC` ⟹ `G = h∘exp` is AC on `[0,1]`.** Extracts the four inputs of the AC fractional
FTC for `G = h∘exp`: continuity on `[0,1]`, the pointwise derivative on `Ioo 0 1`, continuity of
`G'` on the half-open `Ioc 0 1`, and `L¹`-ness of `G'` on `[0,1]`. The `C¹`-on-`Ioc 1 e` hypothesis
gives continuity of `derivWithin h (Ioc 1 e)`, which agrees with `derivWithin h (Icc 1 e)` on
`Ioc 1 e` (the sets agree near any point `> 1`, `derivWithin_congr_set`). -/
lemma HadamardAC.comp_exp {h : ℝ → ℝ} (hh : HadamardAC h) :
    ContinuousOn (fun σ => h (Real.exp σ)) (Set.Icc 0 1) ∧
    (∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun σ => h (Real.exp σ))
        (derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) σ) ∧
    ContinuousOn (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
      (Set.Ioc 0 1) ∧
    IntervalIntegrable
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) volume 0 1 := by
  obtain ⟨hcont, hC1, hint⟩ := hh
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  -- `derivWithin h (Icc 1 e) = derivWithin h (Ioc 1 e)` on `Ioc 1 e`
  have hset : ∀ x ∈ Set.Ioc 1 (Real.exp 1),
      derivWithin h (Set.Icc 1 (Real.exp 1)) x = derivWithin h (Set.Ioc 1 (Real.exp 1)) x := by
    intro x hx
    refine derivWithin_congr_set ?_
    have hx1 : x ≠ 1 := ne_of_gt hx.1
    filter_upwards [compl_singleton_mem_nhds hx1] with y hy
    have hy1 : y ≠ 1 := by simpa using hy
    simp only [Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨a, b⟩ => ⟨lt_of_le_of_ne a (Ne.symm hy1), b⟩, fun ⟨a, b⟩ => ⟨a.le, b⟩⟩
  -- continuity of `G = h∘exp` on `[0,1]`
  have hGcont : ContinuousOn (fun σ => h (Real.exp σ)) (Set.Icc 0 1) := by
    have := continuousOn_comp_exp (by norm_num : (1 : ℝ) ≤ Real.exp 1) hcont
    rwa [Real.log_exp] at this
  -- derivative on `Ioo 0 1`
  have hGderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun σ => h (Real.exp σ))
      (derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) σ := by
    intro σ hσ
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσ.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr hσ.2
    have hmem : Set.Ioc 1 (Real.exp 1) ∈ nhds (Real.exp σ) :=
      Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) Set.Ioo_subset_Ioc_self
    have hdiffAt : DifferentiableAt ℝ h (Real.exp σ) :=
      ((hC1.differentiableOn one_ne_zero) (Real.exp σ) ⟨hlo, hhi.le⟩).differentiableAt hmem
    have hIcc : Set.Icc 1 (Real.exp 1) ∈ nhds (Real.exp σ) := Icc_mem_nhds hlo hhi
    rw [derivWithin_of_mem_nhds hIcc]
    exact (hdiffAt.hasDerivAt).comp σ (Real.hasDerivAt_exp σ)
  -- continuity of `G'` on `Ioc 0 1`
  have hG'cont : ContinuousOn
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Set.Ioc 0 1) := by
    have hud : UniqueDiffOn ℝ (Set.Ioc 1 (Real.exp 1)) := uniqueDiffOn_Ioc 1 (Real.exp 1)
    have hdW : ContinuousOn (derivWithin h (Set.Ioc 1 (Real.exp 1))) (Set.Ioc 1 (Real.exp 1)) :=
      hC1.continuousOn_derivWithin hud le_rfl
    have hmaps : Set.MapsTo Real.exp (Set.Ioc 0 1) (Set.Ioc 1 (Real.exp 1)) :=
      fun σ hσ => ⟨Real.one_lt_exp_iff.mpr hσ.1, Real.exp_le_exp.mpr hσ.2⟩
    have hdWexp : ContinuousOn (fun σ => derivWithin h (Set.Ioc 1 (Real.exp 1)) (Real.exp σ))
        (Set.Ioc 0 1) := hdW.comp Real.continuous_exp.continuousOn hmaps
    have hcongr : Set.EqOn (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ))
        (fun σ => derivWithin h (Set.Ioc 1 (Real.exp 1)) (Real.exp σ)) (Set.Ioc 0 1) :=
      fun σ hσ => hset (Real.exp σ) (hmaps hσ)
    exact (hdWexp.congr hcongr).mul Real.continuous_exp.continuousOn
  exact ⟨hGcont, hGderiv, hG'cont, hint⟩

/-- **Hadamard capstone, AC version.** `ᴴI^κ (δ (ᴴI^{1-κ} h)) = h` on `Ioo 1 e`, for `0<κ<1` and
`HadamardAC h`. Transfer of `rlInt_frac_inv_ac` via the δ-bridge and `HadamardAC.comp_exp`. -/
lemma hadInt_eulerδ_inv_ac {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {h : ℝ → ℝ}
    (hh : HadamardAC h) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hadInt κ (eulerδ (hadInt (1 - κ) h)) t = h t := by
  obtain ⟨hGcont, hGderiv, hG'cont, hG'int⟩ := hh.comp_exp
  have caputo := rlInt_hasDerivAt_caputo_ac hκ1 hGcont hGderiv hG'cont hG'int
  have hpt : ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      eulerδ (hadInt (1 - κ) h) (Real.exp σ)
        = deriv (rlInt 0 (1 - κ) (fun ρ => h (Real.exp ρ))) σ := by
    intro σ hσ
    have hcap := caputo σ hσ
    rw [eulerδ_hadInt_comp_exp hσ.1 hcap, hcap.deriv]
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htτ : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hτmem : Real.log t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.log_pos ht.1, by rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2⟩
  rw [htτ, hadInt_eq_rlInt κ (eulerδ (hadInt (1 - κ) h)) hτmem.1.le]
  have hcongr : rlInt 0 κ (fun σ => eulerδ (hadInt (1 - κ) h) (Real.exp σ)) (Real.log t)
      = rlInt 0 κ (fun σ => deriv (rlInt 0 (1 - κ) (fun ρ => h (Real.exp ρ))) σ) (Real.log t) :=
    rlInt_congr_Ioo hτmem.1.le (fun σ hσ => hpt σ ⟨hσ.1, lt_trans hσ.2 hτmem.2⟩)
  rw [hcongr, rlInt_frac_inv_ac hκ0 hκ1 hτmem hGcont hGderiv hG'cont hG'int]

end HadamardFc
