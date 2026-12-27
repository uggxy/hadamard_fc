import HadamardFc.HadInversionAC

/-!
# Jointly-`C¹` nonlinearity composed with `HadamardAC` arguments is `HadamardAC` (ingredient C2)

If `u, v` are `HadamardAC` and `f` is jointly `C¹` on `[1,e] × ℝ × ℝ`, then the forcing
`h = f(·,u,v)` is `HadamardAC`. Continuity on `[1,e]` and `C¹` on `Ioc 1 e` are compositions;
the transferred `δ`-derivative is `L¹` because the multivariable chain rule writes it as
`e^σ·∂₁f + U′·∂₂f + V′·∂₃f`, a sum of (bounded continuous)·(`L¹`) terms (`U′,V′` are the
transferred `δ`-derivatives of `u,v`, `L¹` by `HadamardAC`).
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

/-- **(C2)** `HadamardAC u`, `HadamardAC v`, `f` jointly `C¹` ⟹ `f(·,u,v)` is `HadamardAC`. -/
lemma comp_jointC1_hadamardAC {f : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)
      (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (hu : HadamardAC u) (hv : HadamardAC v) :
    HadamardAC (fun s => f s (u s) (v s)) := by
  set F : ℝ × ℝ × ℝ → ℝ := fun q => f q.1 q.2.1 q.2.2 with hF
  set S : Set (ℝ × ℝ × ℝ) := Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ)) with hS
  set h₁ : ℝ → ℝ := fun s => f s (u s) (v s) with hh₁def
  set Γ : ℝ → ℝ × ℝ × ℝ := fun σ => (Real.exp σ, (u (Real.exp σ), v (Real.exp σ))) with hΓ
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hFG : ∀ σ, F (Γ σ) = h₁ (Real.exp σ) := by intro σ; simp only [hF, hΓ, hh₁def]
  -- clause 1: continuity on `[1,e]`
  have hcont : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)) := by
    have hcF : ContinuousOn F S := hf1.continuousOn
    have := hcF.comp (continuousOn_id.prodMk (hu.1.prodMk hv.1))
      (fun s hs => ⟨hs, Set.mem_univ _⟩)
    exact this
  -- clause 2: `C¹` on `Ioc 1 e`
  have hmapsIoc : Set.MapsTo (fun t : ℝ => (t, (u t, v t))) (Set.Ioc 1 (Real.exp 1)) S :=
    fun t ht => ⟨Set.Ioc_subset_Icc_self ht, Set.mem_univ _⟩
  have hC1 : ContDiffOn ℝ 1 h₁ (Set.Ioc 1 (Real.exp 1)) :=
    (hf1.comp (contDiffOn_id.prodMk (hu.2.1.prodMk hv.2.1)) hmapsIoc).congr
      (fun t _ => by simp only [hF, hh₁def, Function.comp, id_eq])
  refine ⟨hcont, hC1, ?_⟩
  -- clause 3 setup
  have hmaps01 : Set.MapsTo Real.exp (Set.Icc (0 : ℝ) 1) (Set.Icc 1 (Real.exp 1)) :=
    fun σ hσ => ⟨Real.one_le_exp hσ.1, Real.exp_le_exp.mpr hσ.2⟩
  have hexpcont : ContinuousOn Real.exp (Set.Icc (0 : ℝ) 1) := Real.continuous_exp.continuousOn
  have hΓmaps : Set.MapsTo Γ (Set.Icc 0 1) S := fun σ hσ => ⟨hmaps01 hσ, Set.mem_univ _⟩
  have hΓcont : ContinuousOn Γ (Set.Icc 0 1) :=
    hexpcont.prodMk ((hu.1.comp hexpcont hmaps01).prodMk (hv.1.comp hexpcont hmaps01))
  have huniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc h1e).prod uniqueDiffOn_univ
  have hfd : ContinuousOn (fderivWithin ℝ F S) S := hf1.continuousOn_fderivWithin huniq le_rfl
  have hfdΓ : ContinuousOn (fun σ => fderivWithin ℝ F S (Γ σ)) (Set.Icc 0 1) :=
    hfd.comp hΓcont hΓmaps
  have hP₁cont : ContinuousOn (fun σ => fderivWithin ℝ F S (Γ σ) (1, (0, 0))) (Set.Icc 0 1) :=
    hfdΓ.clm_apply continuousOn_const
  have hP₂cont : ContinuousOn (fun σ => fderivWithin ℝ F S (Γ σ) (0, (1, 0))) (Set.Icc 0 1) :=
    hfdΓ.clm_apply continuousOn_const
  have hP₃cont : ContinuousOn (fun σ => fderivWithin ℝ F S (Γ σ) (0, (0, 1))) (Set.Icc 0 1) :=
    hfdΓ.clm_apply continuousOn_const
  have hU'int : IntervalIntegrable
      (fun σ => derivWithin u (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) volume 0 1 :=
    hu.2.2
  have hV'int : IntervalIntegrable
      (fun σ => derivWithin v (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) volume 0 1 :=
    hv.2.2
  obtain ⟨_, huGderiv, _, _⟩ := hu.comp_exp
  obtain ⟨_, hvGderiv, _, _⟩ := hv.comp_exp
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le (by norm_num)
  -- the `L¹` majorant `RHS = e^σ·∂₁f + U′·∂₂f + V′·∂₃f`
  set RHS : ℝ → ℝ := fun σ =>
    Real.exp σ * fderivWithin ℝ F S (Γ σ) (1, (0, 0))
      + (derivWithin u (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
          * fderivWithin ℝ F S (Γ σ) (0, (1, 0))
      + (derivWithin v (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
          * fderivWithin ℝ F S (Γ σ) (0, (0, 1)) with hRHS
  have hRHSint : IntervalIntegrable RHS volume 0 1 := by
    have t1 : IntervalIntegrable
        (fun σ => Real.exp σ * fderivWithin ℝ F S (Γ σ) (1, (0, 0))) volume 0 1 :=
      (hexpcont.mul hP₁cont).intervalIntegrable_of_Icc (by norm_num)
    have t2 : IntervalIntegrable
        (fun σ => (derivWithin u (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
          * fderivWithin ℝ F S (Γ σ) (0, (1, 0))) volume 0 1 :=
      hU'int.mul_continuousOn (by rw [huIcc]; exact hP₂cont)
    have t3 : IntervalIntegrable
        (fun σ => (derivWithin v (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
          * fderivWithin ℝ F S (Γ σ) (0, (0, 1))) volume 0 1 :=
      hV'int.mul_continuousOn (by rw [huIcc]; exact hP₃cont)
    simp only [hRHS]; exact (t1.add t2).add t3
  -- on `Ioo 0 1`, the transferred `δ`-derivative of `h₁` equals `RHS`
  have hEqOn : Set.EqOn RHS
      (fun σ => derivWithin h₁ (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
      (Set.uIoo 0 1) := by
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro σ hσ
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσ.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr hσ.2
    have hexpmem : Real.exp σ ∈ Set.Ioo 1 (Real.exp 1) := ⟨hlo, hhi⟩
    have hΓmem : Γ σ ∈ S := ⟨⟨hlo.le, hhi.le⟩, Set.mem_univ _⟩
    have hSnhds : S ∈ nhds (Γ σ) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hexpmem, Set.mem_univ _⟩)
        (fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, Set.mem_univ _⟩)
    have hFAt : HasFDerivAt F (fderivWithin ℝ F S (Γ σ)) (Γ σ) :=
      ((hf1.differentiableOn one_ne_zero) (Γ σ) hΓmem).hasFDerivWithinAt.hasFDerivAt hSnhds
    have hΓAt : HasDerivAt Γ
        (Real.exp σ, (derivWithin u (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ,
          derivWithin v (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)) σ :=
      (Real.hasDerivAt_exp σ).prodMk ((huGderiv σ hσ).prodMk (hvGderiv σ hσ))
    have hChain0 := hFAt.comp_hasDerivAt σ hΓAt
    -- rewrite the derivative value by linearity of `fderivWithin F S (Γσ)`
    have hvec : (Real.exp σ, (derivWithin u (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ,
          derivWithin v (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ))
        = Real.exp σ • ((1, (0, 0)) : ℝ × ℝ × ℝ)
          + (derivWithin u (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) •
              ((0, (1, 0)) : ℝ × ℝ × ℝ)
          + (derivWithin v (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) •
              ((0, (0, 1)) : ℝ × ℝ × ℝ) := by
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_one, mul_zero, add_zero, zero_add]
    have hLval : fderivWithin ℝ F S (Γ σ)
        (Real.exp σ, (derivWithin u (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ,
          derivWithin v (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)) = RHS σ := by
      rw [hvec, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, hRHS]
    rw [hLval] at hChain0
    -- `hChain0 : HasDerivAt (F ∘ Γ) (RHS σ) σ`; transport to `fun τ => h₁ (exp τ)`
    have hChain : HasDerivAt (fun τ => h₁ (Real.exp τ)) (RHS σ) σ := by
      have hfun : (fun τ => h₁ (Real.exp τ)) = F ∘ Γ := funext (fun τ => (hFG τ).symm)
      rw [hfun]; exact hChain0
    -- `h₁` is differentiable at `exp σ` (clause 2), giving the FTC/chain match
    have hIocnhds : Set.Ioc 1 (Real.exp 1) ∈ nhds (Real.exp σ) :=
      Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) Set.Ioo_subset_Ioc_self
    have hh1diff : DifferentiableAt ℝ h₁ (Real.exp σ) :=
      ((hC1.differentiableOn one_ne_zero) (Real.exp σ) ⟨hlo, hhi.le⟩).differentiableAt hIocnhds
    have hcomp2 : HasDerivAt (fun τ => h₁ (Real.exp τ))
        (deriv h₁ (Real.exp σ) * Real.exp σ) σ :=
      (hh1diff.hasDerivAt).comp σ (Real.hasDerivAt_exp σ)
    have huniqD : deriv h₁ (Real.exp σ) * Real.exp σ = RHS σ := hcomp2.unique hChain
    have hdW : derivWithin h₁ (Set.Icc 1 (Real.exp 1)) (Real.exp σ) = deriv h₁ (Real.exp σ) :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hlo hhi)
    show RHS σ = derivWithin h₁ (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ
    rw [hdW, huniqD]
  exact hRHSint.congr_uIoo hEqOn

end HadamardFc
