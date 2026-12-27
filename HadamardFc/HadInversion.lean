import HadamardFc.RLSemigroup
import HadamardFc.RLSemigroupInt
import HadamardFc.RLLinear
import HadamardFc.HadDeriv

/-!
# Towards the Hilfer–Hadamard inversion `ᴴD^{α,β} ᴴI^α h = h` (Phase 5.2)

The inversion reduces, after the semigroup collapse `ᴴI^{2-γ}ᴴI^α h = ᴴI^{2-κ}h` and
`δ²ᴴI^{2-κ}h = δ(ᴴI^{1-κ}h)` (κ = β(2-α) ∈ (0,1)), to the **Riemann–Liouville fractional FTC**

  `I^κ (D I^{1-κ} G) = G`     (base `0`, `G = h∘exp ∈ C¹`),

which we prove via the Caputo decomposition `D I^{1-κ}G = I^{1-κ}G' + G(0)·σ^{-κ}/Γ(1-κ)`:

  `I^κ(D I^{1-κ}G) = I^κ I^{1-κ}G' + G(0)·I^κ[σ^{-κ}]/Γ(1-κ) = (G - G(0)) + G(0) = G`.

This file supplies the two algebraic ingredients, both base-point `0` and axiom-clean:

* `rlInt_rpow_neg`  — ingredient (b): `I^κ[σ^{-κ}] = Γ(1-κ)` (power rule at the critical exponent).
* `rlInt_caputo`    — ingredient (c): `I^κ I^{1-κ} G' = G - G(0)` (semigroup + FTC), for `G ∈ C¹`.

The remaining ingredient (a), `D I^{1-κ}G = I^{1-κ}G' + G(0)σ^{-κ}/Γ(1-κ)` (differentiating a
fractional integral: a moving-boundary Leibniz rule with a singular kernel), is the crux and has no
Mathlib support; it is the next target. See `BLUEPRINT.md` row 5.2.
-/

namespace HadamardFc

open scoped Real
open MeasureTheory

/-- **Ingredient (b).** The Riemann–Liouville integral of order `κ` of the critical power `σ^{-κ}`
is the constant `Γ(1-κ)`. (Power rule `rlInt_rpow` with `β = 1-κ`, since the output exponent
`κ + (1-κ) - 1 = 0`.) -/
lemma rlInt_rpow_neg {κ τ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hτ : 0 < τ) :
    rlInt 0 κ (fun s => s ^ (-κ)) τ = Real.Gamma (1 - κ) := by
  have hβ : 0 < 1 - κ := by linarith
  have h := rlInt_rpow (a := 0) (α := κ) (β := 1 - κ) hκ0 hβ hτ
  have hfun : (fun s => ((s : ℝ) - 0) ^ ((1 - κ) - 1)) = (fun s => s ^ (-κ)) := by
    funext s; rw [sub_zero]; congr 1; ring
  rw [hfun] at h
  rw [h, show κ + (1 - κ) = 1 by ring, Real.Gamma_one, sub_zero,
    show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
  ring

/-- **Ingredient (c).** `I^κ I^{1-κ} G' = G - G(0)` on `[0,τ]`, for `G ∈ C¹` (`HasDerivAt` on the
interval with continuous derivative). Combines the RL semigroup (`κ + (1-κ) = 1`) with the ordinary
FTC. This is the Caputo part of the inversion. -/
lemma rlInt_caputo {G : ℝ → ℝ} {κ τ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hτ : 0 ≤ τ)
    (hd : ∀ x ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt G (deriv G x) x)
    (hc : ContinuousOn (deriv G) (Set.Icc 0 τ)) :
    rlInt 0 κ (rlInt 0 (1 - κ) (deriv G)) τ = G τ - G 0 := by
  have hβ : 0 < 1 - κ := by linarith
  rw [rlInt_semigroup hκ0 hβ hτ hc, show κ + (1 - κ) = 1 by ring, rlInt_one]
  exact intervalIntegral.integral_deriv_eq_sub (fun x hx => (hd x hx).differentiableAt)
    (hc.intervalIntegrable_of_Icc hτ)

/-- `rlInt` depends on the integrand only through its values on the open interval `Ioo a t`
(the endpoints are null). A singular-kernel-friendly congruence: no continuity needed. -/
lemma rlInt_congr_Ioo {a t α : ℝ} {f g : ℝ → ℝ} (hat : a ≤ t)
    (h : ∀ s ∈ Set.Ioo a t, f s = g s) : rlInt a α f t = rlInt a α g t := by
  unfold rlInt
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hnt : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
  filter_upwards [hnt] with s hsne hsmem
  rw [Set.uIoc_of_le hat] at hsmem
  rw [h s ⟨hsmem.1, lt_of_le_of_ne hsmem.2 hsne⟩]

/-- Additivity of `rlInt` from interval-integrability of the two kernel products (the
singular-kernel analogue of `rlInt_add`, which needs continuity). -/
lemma rlInt_add_of_int {a t α : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * f s) volume a t)
    (hg : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * g s) volume a t) :
    rlInt a α (fun s => f s + g s) t = rlInt a α f t + rlInt a α g t := by
  unfold rlInt
  rw [← mul_add, ← intervalIntegral.integral_add hf hg]
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

/-- **Integrated Caputo decomposition (steps 1–2 of ingredient (a)).** For `G` absolutely continuous
on `[0,ρ]` (derivative `deriv G` integrable, `HasDerivAt` on the interior) and `ρ > 0`:
`I^{1-κ}G ρ = G(0)·ρ^{1-κ}/Γ(2-κ) + I^{2-κ}(G') ρ`.
Proof: FTC-2 writes `G = G(0) + I¹G'`; linearity splits the fractional integral; the constant term is
the power rule (`rlInt_rpow`) and the `I¹G'` term collapses by the integrable semigroup
(`rlInt_one_semigroup_int`). -/
lemma rlInt_sub_split {G : ℝ → ℝ} {κ ρ : ℝ} (hκ1 : κ < 1) (hρ0 : 0 < ρ)
    (hGcont : ContinuousOn G (Set.Icc 0 ρ))
    (hGderiv : ∀ x ∈ Set.Ioo (0 : ℝ) ρ, HasDerivAt G (deriv G x) x)
    (hG'int : IntervalIntegrable (deriv G) volume 0 ρ) :
    rlInt 0 (1 - κ) G ρ
      = G 0 * ρ ^ (1 - κ) / Real.Gamma (2 - κ) + rlInt 0 (2 - κ) (deriv G) ρ := by
  have hβ1 : (0 : ℝ) < 1 - κ := by linarith
  -- FTC-2 on `[0,x]` for `x ∈ [0,ρ]`
  have hFTC : ∀ x ∈ Set.Icc (0 : ℝ) ρ, G x = G 0 + rlInt 0 1 (deriv G) x := by
    intro x hx
    rw [rlInt_one]
    have hcont : ContinuousOn G (Set.Icc 0 x) := hGcont.mono (Set.Icc_subset_Icc le_rfl hx.2)
    have hder : ∀ y ∈ Set.Ioo (0 : ℝ) x, HasDerivWithinAt G (deriv G y) (Set.Ioi y) y :=
      fun y hy => (hGderiv y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩).hasDerivWithinAt
    have hint : IntervalIntegrable (deriv G) volume 0 x :=
      hG'int.mono_set (by rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hρ0.le]
                          exact Set.Icc_subset_Icc le_rfl hx.2)
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1 hcont hder hint
    linarith [this]
  -- replace `G` by `G 0 + I¹G'` inside the integral
  have hstep1 : rlInt 0 (1 - κ) G ρ
      = rlInt 0 (1 - κ) (fun x => G 0 + rlInt 0 1 (deriv G) x) ρ :=
    rlInt_congr_Ioo hρ0.le (fun x hx => hFTC x ⟨hx.1.le, hx.2.le⟩)
  -- continuity of the primitive on `[0,ρ]` (it equals `G - G 0`)
  have hprimcont : ContinuousOn (rlInt 0 1 (deriv G)) (Set.Icc 0 ρ) := by
    have hg : ContinuousOn (fun x => G x - G 0) (Set.Icc 0 ρ) := hGcont.sub continuousOn_const
    refine hg.congr (fun x hx => ?_)
    show rlInt 0 1 (deriv G) x = G x - G 0
    rw [hFTC x hx]; ring
  -- constant term via the power rule
  have hconst : rlInt 0 (1 - κ) (fun _ => G 0) ρ = G 0 * ρ ^ (1 - κ) / Real.Gamma (2 - κ) := by
    rw [show (fun _ : ℝ => G 0) = (fun x => G 0 * 1) by funext x; ring, rlInt_const_mul]
    have hr := rlInt_rpow (a := 0) (α := 1 - κ) (β := 1) hβ1 one_pos hρ0
    have hfe : (fun s : ℝ => (s - (0 : ℝ)) ^ ((1 : ℝ) - 1)) = (fun _ : ℝ => (1 : ℝ)) := by
      funext s; rw [sub_zero, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
    rw [hfe] at hr
    rw [hr, Real.Gamma_one, sub_zero, show (1 - κ) + 1 = 2 - κ by ring,
      show (2 : ℝ) - κ - 1 = 1 - κ by ring]
    ring
  -- semigroup term
  have hsemi : rlInt 0 (1 - κ) (rlInt 0 1 (deriv G)) ρ = rlInt 0 (2 - κ) (deriv G) ρ := by
    have h := rlInt_one_semigroup_int hβ1 hρ0.le hG'int
    rwa [show (1 - κ) + 1 = 2 - κ by ring] at h
  rw [hstep1, rlInt_add hβ1 hρ0.le continuousOn_const hprimcont, hconst, hsemi]

/-- **Order lowering by `δ` (continuous integrand).** For `φ` continuous on `[0,T]` and `ν > 0`,
`D (I^{ν+1}φ) = I^ν φ` on the open interval. Proof: `I^{ν+1}φ = I¹ (I^ν φ) = ∫₀^· I^ν φ`
(`rlInt_one_semigroup_int'`) and `I^ν φ` is continuous (`rlInt_continuousOn`), so the ordinary FTC
(`integral_hasDerivAt_right`) differentiates it. The clean Leibniz step (no boundary term, since the
inner order `ν` is `> 0`); used for `δ I^{2-κ}h = I^{1-κ}h` in the inversion. -/
lemma rlInt_hasDerivAt_succ {φ : ℝ → ℝ} {ν T : ℝ} (hν : 0 < ν)
    (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    ∀ σ ∈ Set.Ioo (0 : ℝ) T, HasDerivAt (rlInt 0 (ν + 1) φ) (rlInt 0 ν φ σ) σ := by
  intro σ hσ
  have hσ0 : 0 < σ := hσ.1
  have hσT : σ < T := hσ.2
  have hwcont : ContinuousOn (rlInt 0 ν φ) (Set.Icc 0 T) := rlInt_continuousOn hν hφ
  set w := rlInt 0 ν φ with hw
  have hmemU : Set.Ioo (0 : ℝ) T ∈ nhds σ := isOpen_Ioo.mem_nhds hσ
  have hFTC : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, w s) (w σ) σ := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hwcont.mono (Set.Icc_subset_Icc le_rfl hσT.le)).intervalIntegrable_of_Icc hσ0.le
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hwcont.mono Set.Ioo_subset_Icc_self) σ hσ
    · exact hwcont.continuousAt (Icc_mem_nhds hσ0 hσT)
  refine hFTC.congr_of_eventuallyEq ?_
  filter_upwards [hmemU] with ρ hρ
  have hsg := rlInt_one_semigroup_int' hν hρ.1.le
    ((hφ.mono (Set.Icc_subset_Icc le_rfl hρ.2.le)).intervalIntegrable_of_Icc hρ.1.le)
  rw [show (1 : ℝ) + ν = ν + 1 by ring] at hsg
  rw [← rlInt_one, hw, hsg]

/-- **Ingredient (a), C¹ version.** For `G ∈ C¹` on `[0,T]` — explicit derivative `G'` continuous on
the *closed* interval (including the base point `0`) — the Riemann–Liouville integral of order `1-κ`
is differentiable on the open interval, with the Caputo/Leibniz derivative
`D(I^{1-κ}G)(σ) = I^{1-κ}G'(σ) + G(0)·σ^{-κ}/Γ(1-κ)`.

This is the instance the inversion `lemma31_mpr` needs: with a **C¹ forcing** term, `G = h∘exp ∈ C¹`
and `G'` is continuous up to `0`, so `w := I^{1-κ}G'` is continuous (`rlInt_continuousOn`) and the
proof reduces to the ordinary FTC. The general **absolutely-continuous** version (`G'` only on
`Ioc 0 T`, singular at `0`) is deferred to the `⟹` direction; see `BLUEPRINT.md` 5.2.

Proof: `rlInt_sub_split` rewrites `I^{1-κ}G ρ = G(0)ρ^{1-κ}/Γ(2-κ) + I^{2-κ}G' ρ` on `Ioo 0 T`;
the power term differentiates by `Real.hasDerivAt_rpow_const` (`(1-κ)/Γ(2-κ) = 1/Γ(1-κ)`), and
`I^{2-κ}G' = I¹ w` (`rlInt_one_semigroup_int'`) differentiates by the FTC
(`integral_hasDerivAt_right`) to `w σ`. -/
lemma rlInt_hasDerivAt_caputo {G G' : ℝ → ℝ} {κ T : ℝ} (hκ1 : κ < 1)
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    (hGderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) T, HasDerivAt G (G' σ) σ)
    (hG'cont : ContinuousOn G' (Set.Icc 0 T)) :
    ∀ σ ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (rlInt 0 (1 - κ) G)
        (rlInt 0 (1 - κ) G' σ + G 0 * σ ^ (-κ) / Real.Gamma (1 - κ)) σ := by
  intro σ hσ
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  have hσ0 : 0 < σ := hσ.1
  have hσT : σ < T := hσ.2
  have hΓ1 : Real.Gamma (1 - κ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have hwcont : ContinuousOn (rlInt 0 (1 - κ) G') (Set.Icc 0 T) := rlInt_continuousOn hβ hG'cont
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
        (hG'cont.mono (Set.Icc_subset_Icc le_rfl hρT)).intervalIntegrable_of_Icc hρ0.le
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
      · exact (hwcont.mono (Set.Icc_subset_Icc le_rfl hσT.le)).intervalIntegrable_of_Icc hσ0.le
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hwcont.mono Set.Ioo_subset_Icc_self) σ hσ
      · exact hwcont.continuousAt (Icc_mem_nhds hσ0 hσT)
    refine hFTC.congr_of_eventuallyEq ?_
    filter_upwards [hmemU] with ρ hρ
    have hsg := rlInt_one_semigroup_int' hβ hρ.1.le
      ((hG'cont.mono (Set.Icc_subset_Icc le_rfl hρ.2.le)).intervalIntegrable_of_Icc hρ.1.le)
    rw [show (1 : ℝ) + (1 - κ) = 2 - κ by ring] at hsg
    rw [← rlInt_one, hw, hsg]
  -- assemble
  have hfin := (hP1.add hF2).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmemU hsplit)
  have hrw : G 0 * σ ^ (-κ) / Real.Gamma (1 - κ) + w σ
      = w σ + G 0 * σ ^ (-κ) / Real.Gamma (1 - κ) := by ring
  rw [hrw] at hfin
  exact hfin

/-- Integrability of the **double-singular Beta kernel** `(τ-σ)^{κ-1}·σ^{-κ}` on `[0,τ]`
(`0<κ<1`): singular at `σ=τ` (exponent `κ-1>-1`) and at `σ=0` (exponent `-κ>-1`). Split at `τ/2`;
on each half one factor is a singular-but-integrable `rpow` and the other is continuous. -/
lemma betaKernel_intervalIntegrable {κ τ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hτ : 0 < τ) :
    IntervalIntegrable (fun σ => (τ - σ) ^ (κ - 1) * σ ^ (-κ)) volume 0 τ := by
  have hhalf : (0 : ℝ) < τ / 2 := by linarith
  refine IntervalIntegrable.trans (b := τ / 2) ?_ ?_
  · -- on [0, τ/2]: σ^{-κ} integrable (singular at 0), (τ-σ)^{κ-1} continuous
    have hsing : IntervalIntegrable (fun σ => σ ^ (-κ)) volume 0 (τ / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -κ)
    have hcont : ContinuousOn (fun σ => (τ - σ) ^ (κ - 1)) (Set.uIcc (0 : ℝ) (τ / 2)) := by
      rw [Set.uIcc_of_le hhalf.le]
      refine (continuousOn_const.sub continuousOn_id).rpow_const (fun σ hσ => ?_)
      exact Or.inl (ne_of_gt (show (0 : ℝ) < τ - σ by have := hσ.2; linarith))
    exact hsing.continuousOn_mul hcont
  · -- on [τ/2, τ]: (τ-σ)^{κ-1} integrable (singular at τ), σ^{-κ} continuous
    have hsing : IntervalIntegrable (fun σ => (τ - σ) ^ (κ - 1)) volume (τ / 2) τ :=
      rlKernel_intervalIntegrable hκ0
    have hcont : ContinuousOn (fun σ => σ ^ (-κ)) (Set.uIcc (τ / 2) τ) := by
      rw [Set.uIcc_of_le (by linarith : τ / 2 ≤ τ)]
      refine continuousOn_id.rpow_const (fun σ hσ => ?_)
      exact Or.inl (ne_of_gt (show (0 : ℝ) < σ by have := hσ.1; linarith))
    exact hsing.mul_continuousOn hcont

/-- **RL fractional FTC, C¹ version (closed).** For `G ∈ C¹` on `[0,T]` (explicit `G'` continuous on
the closed interval) and `τ ∈ Ioo 0 T`, the order-`κ` RL integral inverts the RL derivative:
`I^κ (D I^{1-κ} G) (τ) = G τ`. Built directly from (a) `rlInt_hasDerivAt_caputo`, the semigroup +
FTC-2 Caputo value `I^κ I^{1-κ}G' = G - G(0)`, and the power rule (b) `rlInt_rpow_neg`
(`I^κ[σ^{-κ}] = Γ(1-κ)`); the `G(0)` terms cancel. -/
lemma rlInt_frac_inv_C1 {G G' : ℝ → ℝ} {κ T τ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    (hGderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) T, HasDerivAt G (G' σ) σ)
    (hG'cont : ContinuousOn G' (Set.Icc 0 T)) :
    rlInt 0 κ (fun σ => deriv (rlInt 0 (1 - κ) G) σ) τ = G τ := by
  obtain ⟨hτ0, hτT⟩ := hτ
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  have hΓ1 : Real.Gamma (1 - κ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have caputo := rlInt_hasDerivAt_caputo hκ1 hGcont hGderiv hG'cont
  -- replace the derivative by (a)'s closed form on `Ioo 0 τ`
  have hstep : rlInt 0 κ (fun σ => deriv (rlInt 0 (1 - κ) G) σ) τ
      = rlInt 0 κ (fun σ => rlInt 0 (1 - κ) G' σ + G 0 / Real.Gamma (1 - κ) * σ ^ (-κ)) τ := by
    refine rlInt_congr_Ioo hτ0.le (fun σ hσ => ?_)
    rw [(caputo σ ⟨hσ.1, lt_trans hσ.2 hτT⟩).deriv]; ring
  -- integrabilities for the split
  have hwcont : ContinuousOn (rlInt 0 (1 - κ) G') (Set.Icc 0 T) := rlInt_continuousOn hβ hG'cont
  have hint_w : IntervalIntegrable
      (fun σ => (τ - σ) ^ (κ - 1) * rlInt 0 (1 - κ) G' σ) volume 0 τ :=
    (rlKernel_intervalIntegrable hκ0).mul_continuousOn (by
      rw [Set.uIcc_of_le hτ0.le]; exact hwcont.mono (Set.Icc_subset_Icc le_rfl hτT.le))
  have hint_p : IntervalIntegrable
      (fun σ => (τ - σ) ^ (κ - 1) * (G 0 / Real.Gamma (1 - κ) * σ ^ (-κ))) volume 0 τ := by
    have heq : (fun σ => (τ - σ) ^ (κ - 1) * (G 0 / Real.Gamma (1 - κ) * σ ^ (-κ)))
        = fun σ => G 0 / Real.Gamma (1 - κ) * ((τ - σ) ^ (κ - 1) * σ ^ (-κ)) := by
      funext σ; ring
    rw [heq]; exact (betaKernel_intervalIntegrable hκ0 hκ1 hτ0).const_mul _
  -- the two pieces
  have hcap : rlInt 0 κ (rlInt 0 (1 - κ) G') τ = G τ - G 0 := by
    have hGcontτ : ContinuousOn G (Set.Icc 0 τ) := hGcont.mono (Set.Icc_subset_Icc le_rfl hτT.le)
    have hG'contτ : ContinuousOn G' (Set.Icc 0 τ) := hG'cont.mono (Set.Icc_subset_Icc le_rfl hτT.le)
    rw [rlInt_semigroup hκ0 hβ hτ0.le hG'contτ, show κ + (1 - κ) = 1 by ring, rlInt_one]
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) τ, HasDerivWithinAt G (G' x) (Set.Ioi x) x :=
      fun x hx => (hGderiv x ⟨hx.1, lt_trans hx.2 hτT⟩).hasDerivWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ0.le hGcontτ hderiv
      (hG'contτ.intervalIntegrable_of_Icc hτ0.le)
  have hconst : rlInt 0 κ (fun σ => G 0 / Real.Gamma (1 - κ) * σ ^ (-κ)) τ = G 0 := by
    rw [rlInt_const_mul, rlInt_rpow_neg hκ0 hκ1 hτ0, div_mul_cancel₀ (G 0) hΓ1]
  rw [hstep, rlInt_add_of_int hint_w hint_p, hcap, hconst]
  ring

/-- **De-risk capstone (RL fractional FTC).** Assuming ingredient (a) (`ha`: the Caputo
decomposition of `D(I^{1-κ}G)`) and the Caputo value (c) (`hcap`: `I^κ I^{1-κ}G' = G - G(0)`), plus
the two integrability side-conditions needed to split the integral, the RL fractional integral
inverts the RL fractional derivative: `I^κ(D I^{1-κ}G) = G`. Ingredient (b) `rlInt_rpow_neg` is
used internally. This validates that (a)+(b)+(c) compose; (a) and the side-conditions are the
remaining obligations. -/
lemma rlInt_frac_inv {G : ℝ → ℝ} {κ τ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hτ0 : 0 < τ)
    (hint_w : IntervalIntegrable
      (fun σ => (τ - σ) ^ (κ - 1) * rlInt 0 (1 - κ) (deriv G) σ) volume 0 τ)
    (hint_p : IntervalIntegrable
      (fun σ => (τ - σ) ^ (κ - 1) * (G 0 / Real.Gamma (1 - κ) * σ ^ (-κ))) volume 0 τ)
    (hcap : rlInt 0 κ (rlInt 0 (1 - κ) (deriv G)) τ = G τ - G 0)
    (ha : ∀ σ ∈ Set.Ioo (0 : ℝ) τ,
      deriv (rlInt 0 (1 - κ) G) σ
        = rlInt 0 (1 - κ) (deriv G) σ + G 0 * σ ^ (-κ) / Real.Gamma (1 - κ)) :
    rlInt 0 κ (fun σ => deriv (rlInt 0 (1 - κ) G) σ) τ = G τ := by
  have hΓ : Real.Gamma (1 - κ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hc1 : rlInt 0 κ (fun σ => deriv (rlInt 0 (1 - κ) G) σ) τ
      = rlInt 0 κ (fun σ => rlInt 0 (1 - κ) (deriv G) σ
          + G 0 / Real.Gamma (1 - κ) * σ ^ (-κ)) τ := by
    refine rlInt_congr_Ioo hτ0.le (fun σ hσ => ?_)
    rw [ha σ hσ]; ring
  rw [hc1, rlInt_add_of_int hint_w hint_p, hcap, rlInt_const_mul,
    rlInt_rpow_neg hκ0 hκ1 hτ0, div_mul_cancel₀ (G 0) hΓ]
  ring

/-! ### Transfer to the Hadamard setting (`t = e^τ`) -/

/-- **Bridge (HasDerivAt).** If the RL integral `I^ν (g∘exp)` has derivative `D` at `τ > 0`, then the
Hadamard integral `ᴴI^ν g` is differentiable at `e^τ` with derivative `D / e^τ`. Obtained from
`ᴴI^ν g = (I^ν (g∘exp)) ∘ log` near `e^τ` (`hadInt_eq_rlInt`) and the chain rule through `log`. -/
lemma hadInt_comp_log_hasDerivAt {ν D : ℝ} {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hD : HasDerivAt (rlInt 0 ν (fun ρ => g (Real.exp ρ))) D τ) :
    HasDerivAt (hadInt ν g) (D / Real.exp τ) (Real.exp τ) := by
  have hexppos : (0 : ℝ) < Real.exp τ := Real.exp_pos τ
  have hlog : HasDerivAt Real.log (Real.exp τ)⁻¹ (Real.exp τ) :=
    Real.hasDerivAt_log (ne_of_gt hexppos)
  have hFe : HasDerivAt (fun σ => hadInt ν g (Real.exp σ)) D (Real.log (Real.exp τ)) := by
    rw [Real.log_exp]
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hτ)] with σ hσ
    have hσ' : (0 : ℝ) < σ := hσ
    exact hadInt_eq_rlInt ν g hσ'.le
  have hcomp := hFe.comp (Real.exp τ) hlog
  have hEq : hadInt ν g =ᶠ[nhds (Real.exp τ)]
      ((fun σ => hadInt ν g (Real.exp σ)) ∘ Real.log) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hexppos)] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [Function.comp_apply, Real.exp_log ht']
  rw [div_eq_mul_inv]
  exact hcomp.congr_of_eventuallyEq hEq

/-- **Bridge (δ).** `δ (ᴴI^ν g) (e^τ) = D` when `I^ν (g∘exp)` has derivative `D` at `τ > 0`.
The Euler operator `δ = t d/dt` cancels the `1/e^τ` from `hadInt_comp_log_hasDerivAt`. -/
lemma eulerδ_hadInt_comp_exp {ν D : ℝ} {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hD : HasDerivAt (rlInt 0 ν (fun ρ => g (Real.exp ρ))) D τ) :
    eulerδ (hadInt ν g) (Real.exp τ) = D := by
  have hne : Real.exp τ ≠ 0 := Real.exp_ne_zero τ
  have hHD := hadInt_comp_log_hasDerivAt hτ hD
  unfold eulerδ
  rw [hHD.deriv, mul_comm, div_mul_cancel₀ D hne]

/-- **Hadamard order lowering by `δ`.** `δ (ᴴI^{ν+1} h) = ᴴI^ν h` on `Ioo 1 e`, for `ν > 0` and `h`
continuous on `[1,e]` (transfer of `rlInt_hasDerivAt_succ` via the δ-bridge). -/
lemma eulerδ_hadInt_succ {ν : ℝ} (hν : 0 < ν) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), eulerδ (hadInt (ν + 1) h) t = hadInt ν h t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htτ : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hτmem : Real.log t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.log_pos ht.1, ?_⟩
    rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2
  have hge : ContinuousOn (fun ρ => h (Real.exp ρ)) (Set.Icc 0 1) := by
    have := continuousOn_comp_exp (by norm_num : (1 : ℝ) ≤ Real.exp 1) hh
    rwa [Real.log_exp] at this
  have hsucc := rlInt_hasDerivAt_succ hν hge (Real.log t) hτmem
  have hbridge := eulerδ_hadInt_comp_exp hτmem.1 hsucc
  rw [htτ, hbridge, ← hadInt_eq_rlInt ν h hτmem.1.le]

/-- Congruence for `hadInt` on the open base interval: it depends on the integrand only through its
values on `Ioo 1 t` (transfer of `rlInt_congr_Ioo`). -/
lemma hadInt_congr_Ioo {ν t : ℝ} {f g : ℝ → ℝ} (ht : 1 ≤ t)
    (h : ∀ s ∈ Set.Ioo 1 t, f s = g s) : hadInt ν f t = hadInt ν g t := by
  rw [hadInt_eq_rlInt' ν f ht, hadInt_eq_rlInt' ν g ht]
  refine rlInt_congr_Ioo (Real.log_nonneg ht) (fun σ hσ => ?_)
  have hmem : Real.exp σ ∈ Set.Ioo 1 t := by
    constructor
    · rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hσ.1
    · rw [← Real.exp_log (show (0:ℝ) < t by linarith)]; exact Real.exp_lt_exp.mpr hσ.2
  exact h (Real.exp σ) hmem

/-- **C¹ forcing ⟹ `G = h∘exp ∈ C¹`.** From `h ∈ C¹` on `[1,e]` extract the three inputs of
`rlInt_frac_inv_C1`/`rlInt_hasDerivAt_caputo` for `G = h∘exp` on `[0,1]`: continuity, the pointwise
derivative on `Ioo 0 1` (chain rule through `exp`, with `G' σ = derivWithin h [1,e] (e^σ)·e^σ`), and
continuity of `G'` on the *closed* `[0,1]` (uses `derivWithin`, continuous up to the endpoints where
the two-sided `deriv h` may not exist). -/
lemma contDiffOn_one_comp_exp {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) :
    ContinuousOn (fun σ => h (Real.exp σ)) (Set.Icc 0 1) ∧
    (∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun σ => h (Real.exp σ))
        (derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) σ) ∧
    ContinuousOn (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
      (Set.Icc 0 1) := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hud : UniqueDiffOn ℝ (Set.Icc 1 (Real.exp 1)) := uniqueDiffOn_Icc h1e
  have hcontE : ContinuousOn (fun σ => h (Real.exp σ)) (Set.Icc 0 1) := by
    have := continuousOn_comp_exp (by norm_num : (1 : ℝ) ≤ Real.exp 1) hh.continuousOn
    rwa [Real.log_exp] at this
  have hmemIoo : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, Real.exp σ ∈ Set.Ioo 1 (Real.exp 1) := by
    intro σ hσ
    exact ⟨Real.one_lt_exp_iff.mpr hσ.1, Real.exp_lt_exp.mpr hσ.2⟩
  have hderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun σ => h (Real.exp σ))
      (derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) σ := by
    intro σ hσ
    obtain ⟨hlo, hhi⟩ := hmemIoo σ hσ
    have hmem : Set.Icc 1 (Real.exp 1) ∈ nhds (Real.exp σ) := Icc_mem_nhds hlo hhi
    have hdiffAt : DifferentiableAt ℝ h (Real.exp σ) :=
      ((hh.differentiableOn one_ne_zero) (Real.exp σ) ⟨hlo.le, hhi.le⟩).differentiableAt hmem
    rw [derivWithin_of_mem_nhds hmem]
    exact (hdiffAt.hasDerivAt).comp σ (Real.hasDerivAt_exp σ)
  refine ⟨hcontE, hderiv, ?_⟩
  have hdW : ContinuousOn (derivWithin h (Set.Icc 1 (Real.exp 1))) (Set.Icc 1 (Real.exp 1)) :=
    hh.continuousOn_derivWithin hud le_rfl
  have hmaps : Set.MapsTo Real.exp (Set.Icc 0 1) (Set.Icc 1 (Real.exp 1)) :=
    fun σ hσ => ⟨Real.one_le_exp hσ.1, Real.exp_le_exp.mpr hσ.2⟩
  exact (hdW.comp Real.continuous_exp.continuousOn hmaps).mul Real.continuous_exp.continuousOn

/-- **Hadamard capstone (2c).** `ᴴI^κ (δ (ᴴI^{1-κ} h)) = h` on `Ioo 1 e`, for `0<κ<1` and `h ∈ C¹`
on `[1,e]`. Transfer of `rlInt_frac_inv_C1` via the δ-bridge and `contDiffOn_one_comp_exp`. -/
lemma hadInt_eulerδ_inv {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hadInt κ (eulerδ (hadInt (1 - κ) h)) t = h t := by
  obtain ⟨hGcont, hGderiv, hG'cont⟩ := contDiffOn_one_comp_exp hh
  have caputo := rlInt_hasDerivAt_caputo hκ1 hGcont hGderiv hG'cont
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
  rw [hcongr, rlInt_frac_inv_C1 hκ0 hκ1 hτmem hGcont hGderiv hG'cont]

/-- `δ` respects agreement on the open interval: if `f = g` on `Ioo 1 e`, then `δf = δg` there
(the two functions coincide on an open neighbourhood of each interior point, so their derivatives
agree). -/
lemma eulerδ_congr_Ioo {f g : ℝ → ℝ} (hfg : ∀ s ∈ Set.Ioo 1 (Real.exp 1), f s = g s) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), eulerδ f t = eulerδ g t := by
  intro t ht
  unfold eulerδ
  rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hfg).deriv_eq]

/-- **Left-inverse of the Hilfer–Hadamard derivative (Phase 5.2 capstone).** For `α > 0`,
`0 < (2-α)(1-β)` (so `γ < 2`) and `0 < β(2-α) < 1` (so `κ ∈ (0,1)`), and a `C¹` forcing `h`,
`ᴴD^{α,β} (ᴴI^α h) = h` on `Ioo 1 e`. Assembled from the Hadamard semigroup (inner collapse to
`ᴴI^{2-κ}`), two `δ`-order-lowering steps (`eulerδ_hadInt_succ`, kept consistent through
`eulerδ_congr_Ioo`), and the fractional FTC capstone `hadInt_eulerδ_inv`. -/
theorem hhD2_hadInt_eq {α β : ℝ} (hα : 0 < α) (hβ2α : 0 < (2 - α) * (1 - β))
    (hκ0 : 0 < β * (2 - α)) (hκ1 : β * (2 - α) < 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hhD2 α β (hadInt α h) t = h t := by
  have hhcont : ContinuousOn h (Set.Icc 1 (Real.exp 1)) := hh.continuousOn
  have horder : (2 - α) * (1 - β) + α = (1 - β * (2 - α)) + 1 := by ring
  -- (1) inner Hadamard semigroup collapse: `ᴴI^{2-γ}(ᴴI^α h) = ᴴI^{2-κ} h` on `Ioo 1 e`
  have hstep1 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt ((2 - α) * (1 - β)) (hadInt α h) t = hadInt ((1 - β * (2 - α)) + 1) h t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hexp : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
    have hcont' : ContinuousOn h (Set.Icc 1 (Real.exp (Real.log t))) := by
      rw [← hexp]; exact hhcont.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
    rw [hexp, hadInt_semigroup hβ2α hα (Real.log_nonneg ht.1.le) hcont', horder]
  -- (3) first `δ`-lowering: `δ(ᴴI^{2-κ} h) = ᴴI^{1-κ} h` on `Ioo 1 e`
  have hstep3 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((1 - β * (2 - α)) + 1) h) t = hadInt (1 - β * (2 - α)) h t :=
    eulerδ_hadInt_succ (by linarith [hκ1] : (0 : ℝ) < 1 - β * (2 - α)) hhcont
  -- (*) `δ(ᴴI^{2-γ}(ᴴI^α h)) = ᴴI^{1-κ} h` on `Ioo 1 e`
  have hStar : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt α h)) s = hadInt (1 - β * (2 - α)) h s := by
    intro s hs
    rw [eulerδ_congr_Ioo hstep1 s hs, hstep3 s hs]
  -- (4) second `δ`: `δ²(…) = δ(ᴴI^{1-κ} h)` on `Ioo 1 e`
  have hStar2 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt α h))) s
        = eulerδ (hadInt (1 - β * (2 - α)) h) s := eulerδ_congr_Ioo hStar
  -- (5)+(6) outer `ᴴI^κ` congruence, then the fractional FTC capstone
  intro t ht
  show hadInt (β * (2 - α))
      (eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt α h)))) t = h t
  rw [hadInt_congr_Ioo ht.1.le
      (fun s hs => hStar2 s (Set.Ioo_subset_Ioo le_rfl ht.2.le hs))]
  exact hadInt_eulerδ_inv hκ0 hκ1 hh t ht

end HadamardFc
