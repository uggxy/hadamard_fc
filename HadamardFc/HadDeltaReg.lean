import HadamardFc.HadReg
import HadamardFc.HadLemma31AC
import HadamardFc.RLContInt

/-!
# `δw` of a Φ-shape is `HadamardAC` (Phase 5.3c, one-sided fix)

The forward `hhD2` inversion needs `δw = δ(ᴴI^{2-γ}u)` to agree on `Ioo 1 e` with a `HadamardAC`
function — the correct **one-sided** replacement for "`δw` continuous on the closed `[1,e]`", which
literally fails at `t=1` for genuine solutions (`eulerδ` uses the two-sided `deriv`, and for the
fixed-point shape `ᴴI^{2-γ}u ≡ 0` below `1`, so the two-sided derivative at `1` does not exist).

For a Φ-shape `w = c·(log)^{γ-1} − k·ᴴI¹w + ᴴI^α h` the `⟸` calculus gives
`δw = N := c·Γγ − k·ᴴI^{2-γ}w + ᴴI^{1-κ}h` on `Ioo` (`eulerδ_hadInt_p_logform`), and `N` **is**
`HadamardAC`: continuous on `[1,e]`, `C¹` on `Ioc`, and `δ²w = δN ∈ L¹` near `1` (the `σ^{-κ}` term is
`L¹` as `κ<1`, and `ᴴI^{1-κ}` of the `L¹` forcing derivative is `L¹` by `rlInt_intervalIntegrable_of_int`).
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

/-- **The `δw` of a Φ-shape is `HadamardAC`.** For a shape `w` (satisfying `hform`) with `HadamardAC`
forcing `h`, the function `N = c·Γγ − k·ᴴI^{(2-α)(1-β)}w + ᴴI^{1-β(2-α)}h` — which equals
`eulerδ(ᴴI^{(2-α)(1-β)}w)` on `Ioo 1 e` (`eulerδ_hadInt_p_logform`) — is `HadamardAC`. -/
lemma shape_delta_hadamardAC {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) (hκ1 : β * (2 - α) < 1)
    {w h : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : HadamardAC h)
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    HadamardAC (fun t => c * Real.Gamma γ - k * hadInt ((2 - α) * (1 - β)) w t
        + hadInt (1 - β * (2 - α)) h t) := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have h1e' : (1 : ℝ) ≤ Real.exp 1 := h1e.le
  have hβ : (0 : ℝ) < 1 - β * (2 - α) := by linarith
  set p := (2 - α) * (1 - β) with hpdef
  set κ := β * (2 - α) with hκdef
  set N := fun t => c * Real.Gamma γ - k * hadInt p w t + hadInt (1 - κ) h t with hNdef
  set f' := fun t => N t / t with hf'def
  set e₃ := fun t => (rlInt 0 (1 - κ)
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t)
      + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) / t with he₃def
  -- `N` is continuous on `[1,e]`
  have hpw_Icc : ContinuousOn (hadInt p w) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn hp h1e' hw
  have hN_Icc : ContinuousOn N (Set.Icc 1 (Real.exp 1)) :=
    (continuousOn_const.sub (hpw_Icc.const_mul k)).add (hadInt_continuousOn hβ h1e' hh.1)
  have hf'_Icc : ContinuousOn f' (Set.Icc 1 (Real.exp 1)) :=
    hN_Icc.div continuousOn_id (fun t ht => by linarith [ht.1])
  have he₃_Ioc : ContinuousOn e₃ (Set.Ioc 1 (Real.exp 1)) :=
    oneSubκ_caputoDeriv_continuousOn_Ioc_ac hκ1 hh
  -- `ᴴI^p w` has derivative `f'` on `Ioo`, so `N` has derivative `-k f' + e₃`
  have hH1 : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt (hadInt p w) (f' t) t :=
    fun t ht => hadInt_p_logform_hasDerivAt hγeq hγ1 hα hp hw hh.1 hform t ht
  have hN' : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt N (0 - k * f' t + e₃ t) t :=
    fun t ht => ((hasDerivAt_const t (c * Real.Gamma γ)).sub ((hH1 t ht).const_mul k)).add
      (hadInt_oneSubκ_hasDerivAt_ac hκ1 hh t ht)
  have hN'_Ioc : ContinuousOn (fun t => 0 - k * f' t + e₃ t) (Set.Ioc 1 (Real.exp 1)) :=
    (continuousOn_const.sub ((hf'_Icc.mono Set.Ioc_subset_Icc_self).const_mul k)).add he₃_Ioc
  -- clause 2: `N ∈ C¹(Ioc 1 e)`
  have hclause2 : ContDiffOn ℝ 1 N (Set.Ioc 1 (Real.exp 1)) :=
    (contDiffOn_one_Ioc_of_hasDerivAt (hN_Icc.mono Set.Ioc_subset_Icc_self) hN'_Ioc hN').1
  -- clause 3: `δ²w = δN ∈ L¹` near `1`
  have hclause3 : IntervalIntegrable
      (fun σ => derivWithin N (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) volume 0 1 := by
    have hsum : IntervalIntegrable (fun σ => -k * N (Real.exp σ)
        + (rlInt 0 (1 - κ)
            (fun ρ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp ρ) * Real.exp ρ) σ
          + h 1 * σ ^ (-κ) / Real.Gamma (1 - κ))) volume 0 1 := by
      have hmaps : Set.MapsTo Real.exp (Set.Icc 0 1) (Set.Icc 1 (Real.exp 1)) :=
        fun σ hσ => ⟨Real.one_le_exp_iff.mpr hσ.1, Real.exp_le_exp.mpr hσ.2⟩
      refine (((hN_Icc.comp Real.continuous_exp.continuousOn hmaps).intervalIntegrable_of_Icc
          zero_le_one).const_mul (-k)).add (IntervalIntegrable.add ?_ ?_)
      · exact rlInt_intervalIntegrable_of_int hβ hh.comp_exp.2.2.2 one_pos le_rfl
      · exact ((intervalIntegral.intervalIntegrable_rpow' (show (-1 : ℝ) < -κ by linarith)).const_mul
          (h 1)).div_const _
    refine hsum.congr_uIoo ?_
    rw [Set.uIoo_of_le zero_le_one]
    intro σ hσ
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσ.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr hσ.2
    have hene : Real.exp σ ≠ 0 := (Real.exp_pos σ).ne'
    have hd := hN' (Real.exp σ) ⟨hlo, hhi⟩
    show -k * N (Real.exp σ) + (rlInt 0 (1 - κ)
        (fun ρ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp ρ) * Real.exp ρ) σ
        + h 1 * σ ^ (-κ) / Real.Gamma (1 - κ))
        = derivWithin N (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hlo hhi), hd.deriv]
    simp only [hf'def, he₃def, Real.log_exp]
    field_simp
    ring
  exact ⟨hN_Icc, hclause2, hclause3⟩

/-- The companion identity: for a Φ-shape, `eulerδ(ᴴI^{2-γ}w)` equals that `HadamardAC` function `N`
on `Ioo 1 e`. (Just `eulerδ_hadInt_p_logform` with `(2-α)(1-β)+α-1 = 1-β(2-α)`.) -/
lemma shape_delta_eq {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β))
    {w h : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1)))
    (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) w) t
        = c * Real.Gamma γ - k * hadInt ((2 - α) * (1 - β)) w t + hadInt (1 - β * (2 - α)) h t := by
  intro t ht
  rw [eulerδ_hadInt_p_logform hγeq hγ1 hα hp hw hh hform t ht,
    show (2 - α) * (1 - β) + α - 1 = 1 - β * (2 - α) by ring]

end HadamardFc
