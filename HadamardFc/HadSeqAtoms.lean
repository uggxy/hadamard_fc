import HadamardFc.HadInversion

/-!
# Sequential Hilfer–Hadamard derivative atoms (towards Lemma 3.1 `⟸`)

The converse of Lemma 3.1 ("follows by direct computation" in the paper) is verified by applying
the sequential operator `seqD = ᴴD^{α,β} + k·ᴴD^{α-1,β}` to the integral form `Φ₁` and collapsing
every term. This file provides the per-term atoms, each stated on the open interval `Ioo 1 e`
(where the two-sided `deriv` inside `eulerδ` is meaningful) with `κ = β(2-α) ∈ (0,1)`,
`2-γ = (2-α)(1-β) ∈ (0,1)`:

* `hhD1_hadInt_eq`      — `ᴴD^{α-1,β}(ᴴI^α h) = ᴴI¹ h`
* `hhD2_hadIntOne_eq`   — `ᴴD^{α,β}(ᴴI¹ f)   = ᴴD^{α-1,β} f`
* `hhD1_hadIntOne_eq`   — `ᴴD^{α-1,β}(ᴴI¹ f) = ᴴI^{2-α} f`
* `hhD2_logRpow_eq`     — `ᴴD^{α,β}[(log t)^{γ-1}]   = 0`
* `hhD1_logRpow_eq`     — `ᴴD^{α-1,β}[(log t)^{γ-1}] = Γ(γ)/Γ(κ+1)·(log t)^κ`

together with the known inversion `hhD2_hadInt_eq` (`ᴴD^{α,β}(ᴴI^α h) = h`) these are the pieces of
the `(★)/(★★)` cancellation that yields `seqD(Φ₁) = h`.
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

/-- **Additivity of `ᴴI^α` for integrable integrands** (transfer of `rlInt_add_of_int`). Unlike
`hadInt_add`, this does not need continuity — only interval-integrability of each kernel-weighted
integrand on `[0, log t]`. Used once in the `lemma31_mpr` assembly to separate the single singular
term `δ(ᴴI^{1-κ}h₁)` from the continuous remainder of `δ²(ᴴI^{2-γ}Φ₁)`. -/
lemma hadInt_add_of_int {α t : ℝ} {f g : ℝ → ℝ} (ht : 1 ≤ t)
    (hf : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (α - 1) * f (Real.exp σ))
      volume 0 (Real.log t))
    (hg : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (α - 1) * g (Real.exp σ))
      volume 0 (Real.log t)) :
    hadInt α (fun s => f s + g s) t = hadInt α f t + hadInt α g t := by
  rw [hadInt_eq_rlInt' α _ ht, hadInt_eq_rlInt' α f ht, hadInt_eq_rlInt' α g ht]
  exact rlInt_add_of_int (f := fun σ => f (Real.exp σ)) (g := fun σ => g (Real.exp σ)) hf hg

/-- **A1.** `ᴴD^{α-1,β}(ᴴI^α h) = ᴴI¹ h` on `Ioo 1 e`. Mirror of `hhD2_hadInt_eq` with a single `δ`:
collapse `ᴴI^{2-γ}(ᴴI^α h)=ᴴI^{2-κ}h`, lower `δ ᴴI^{2-κ}h=ᴴI^{1-κ}h`, then `ᴴI^κ ᴴI^{1-κ}h=ᴴI¹h`. -/
theorem hhD1_hadInt_eq {α β : ℝ} (hα : 0 < α) (hγ : 0 < (2 - α) * (1 - β))
    (hκ0 : 0 < β * (2 - α)) (hκ1 : β * (2 - α) < 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hhD1 α β (hadInt α h) t = hadInt 1 h t := by
  have horder : (2 - α) * (1 - β) + α = (1 - β * (2 - α)) + 1 := by ring
  have hstep1 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt ((2 - α) * (1 - β)) (hadInt α h) t = hadInt ((1 - β * (2 - α)) + 1) h t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hexp : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
    have hcont' : ContinuousOn h (Set.Icc 1 (Real.exp (Real.log t))) := by
      rw [← hexp]; exact hh.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
    rw [hexp, hadInt_semigroup hγ hα (Real.log_nonneg ht.1.le) hcont', horder]
  have hstep3 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((1 - β * (2 - α)) + 1) h) t = hadInt (1 - β * (2 - α)) h t :=
    eulerδ_hadInt_succ (by linarith [hκ1] : (0 : ℝ) < 1 - β * (2 - α)) hh
  have hStar : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt α h)) s = hadInt (1 - β * (2 - α)) h s := by
    intro s hs
    rw [eulerδ_congr_Ioo hstep1 s hs, hstep3 s hs]
  intro t ht
  show hadInt (β * (2 - α)) (eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt α h))) t = hadInt 1 h t
  rw [hadInt_congr_Ioo ht.1.le (fun s hs => hStar s (Set.Ioo_subset_Ioo le_rfl ht.2.le hs))]
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hexp : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hcont' : ContinuousOn h (Set.Icc 1 (Real.exp (Real.log t))) := by
    rw [← hexp]; exact hh.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
  rw [hexp, hadInt_semigroup hκ0 (by linarith [hκ1] : (0 : ℝ) < 1 - β * (2 - α))
      (Real.log_nonneg ht.1.le) hcont']
  congr 1
  ring

/-- **A2.** `ᴴD^{α,β}(ᴴI¹ f) = ᴴD^{α-1,β} f` on `Ioo 1 e`. Collapse the inner integral
`ᴴI^{2-γ}(ᴴI¹ f) = ᴴI^{3-γ}f`, lower `δ ᴴI^{3-γ}f = ᴴI^{2-γ}f`, leaving
`ᴴD^{α,β}(ᴴI¹ f) = ᴴI^κ δ ᴴI^{2-γ} f = ᴴD^{α-1,β} f`. Here `f` need only be continuous. -/
theorem hhD2_hadIntOne_eq {α β : ℝ} (hγ : 0 < (2 - α) * (1 - β)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hhD2 α β (hadInt 1 f) t = hhD1 α β f t := by
  -- inner collapse `ᴴI^{2-γ}(ᴴI¹ f) = ᴴI^{(2-γ)+1} f` on `Ioo 1 e`
  have hstep1 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt ((2 - α) * (1 - β)) (hadInt 1 f) t = hadInt (((2 - α) * (1 - β)) + 1) f t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hexp : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
    have hcont' : ContinuousOn f (Set.Icc 1 (Real.exp (Real.log t))) := by
      rw [← hexp]; exact hf.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
    rw [hexp, hadInt_semigroup hγ one_pos (Real.log_nonneg ht.1.le) hcont']
  -- lower one order: `δ ᴴI^{(2-γ)+1} f = ᴴI^{2-γ} f` on `Ioo 1 e`
  have hstep3 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt (((2 - α) * (1 - β)) + 1) f) t = hadInt ((2 - α) * (1 - β)) f t :=
    eulerδ_hadInt_succ hγ hf
  -- inner `δ`-image agrees with `ᴴI^{2-γ} f` on the open interval
  have hStar : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt 1 f)) s = hadInt ((2 - α) * (1 - β)) f s := by
    intro s hs
    rw [eulerδ_congr_Ioo hstep1 s hs, hstep3 s hs]
  intro t ht
  show hadInt (β * (2 - α))
      (eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt 1 f)))) t
    = hadInt (β * (2 - α)) (eulerδ (hadInt ((2 - α) * (1 - β)) f)) t
  exact hadInt_congr_Ioo ht.1.le
    (fun s hs => eulerδ_congr_Ioo hStar s (Set.Ioo_subset_Ioo le_rfl ht.2.le hs))

/-- **A3.** `ᴴD^{α-1,β}(ᴴI¹ f) = ᴴI^{2-α} f` on `Ioo 1 e`. As A2 but with one `δ`:
`ᴴI^κ δ ᴴI^{3-γ}f = ᴴI^κ ᴴI^{2-γ}f = ᴴI^{κ+2-γ}f = ᴴI^{2-α}f` (`κ+2-γ = 2-α`). -/
theorem hhD1_hadIntOne_eq {α β : ℝ} (hγ : 0 < (2 - α) * (1 - β))
    (hκ0 : 0 < β * (2 - α)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hhD1 α β (hadInt 1 f) t = hadInt (2 - α) f t := by
  have hstep1 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt ((2 - α) * (1 - β)) (hadInt 1 f) t = hadInt (((2 - α) * (1 - β)) + 1) f t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hexp : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
    have hcont' : ContinuousOn f (Set.Icc 1 (Real.exp (Real.log t))) := by
      rw [← hexp]; exact hf.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
    rw [hexp, hadInt_semigroup hγ one_pos (Real.log_nonneg ht.1.le) hcont']
  have hstep3 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt (((2 - α) * (1 - β)) + 1) f) t = hadInt ((2 - α) * (1 - β)) f t :=
    eulerδ_hadInt_succ hγ hf
  have hStar : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt 1 f)) s = hadInt ((2 - α) * (1 - β)) f s := by
    intro s hs
    rw [eulerδ_congr_Ioo hstep1 s hs, hstep3 s hs]
  intro t ht
  show hadInt (β * (2 - α)) (eulerδ (hadInt ((2 - α) * (1 - β)) (hadInt 1 f))) t
    = hadInt (2 - α) f t
  rw [hadInt_congr_Ioo ht.1.le (fun s hs => hStar s (Set.Ioo_subset_Ioo le_rfl ht.2.le hs))]
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hexp : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hcont' : ContinuousOn f (Set.Icc 1 (Real.exp (Real.log t))) := by
    rw [← hexp]; exact hf.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
  rw [hexp, hadInt_semigroup hκ0 hγ (Real.log_nonneg ht.1.le) hcont']
  congr 1
  ring

/-- Shared first step of the log-power atoms: `ᴴI^{2-γ}[(log s)^{γ-1}] = Γ(γ)·log t` on `Ioo 1 e`.
Power rule with `(2-γ)+γ = 2` and `Γ(2) = 1`. -/
lemma hadInt_2γ_logRpow {α β γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ0 : 0 < γ)
    (hp : 0 < (2 - α) * (1 - β)) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt ((2 - α) * (1 - β)) (fun s => (Real.log s) ^ (γ - 1)) t = Real.Gamma γ * Real.log t := by
  intro t ht
  have hsum : (2 - α) * (1 - β) + γ = 2 := by rw [hγeq]; ring
  rw [hadInt_rpow_log hp hγ0 ht.1, hsum, Real.Gamma_two, div_one,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- **A4.** `ᴴD^{α,β}[(log t)^{γ-1}] = 0` on `Ioo 1 e`. The inner integral gives `Γ(γ)·log t`,
so `δ(Γ(γ)·log) = Γ(γ)` is constant and `δ²` annihilates it. -/
theorem hhD2_logRpow_eq {α β γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ0 : 0 < γ)
    (hp : 0 < (2 - α) * (1 - β)) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hhD2 α β (fun s => (Real.log s) ^ (γ - 1)) t = 0 := by
  have hstep1 := hadInt_2γ_logRpow hγeq hγ0 hp
  have hstep2 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) (fun s => (Real.log s) ^ (γ - 1))) t = Real.Gamma γ := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    rw [eulerδ_congr_Ioo hstep1 t ht]
    have hd : HasDerivAt (fun s => Real.Gamma γ * Real.log s) (Real.Gamma γ * t⁻¹) t :=
      (Real.hasDerivAt_log (ne_of_gt htpos)).const_mul (Real.Gamma γ)
    unfold eulerδ
    rw [hd.deriv, show t * (Real.Gamma γ * t⁻¹) = Real.Gamma γ * (t * t⁻¹) by ring,
        mul_inv_cancel₀ (ne_of_gt htpos), mul_one]
  have hstep3 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) (fun s => (Real.log s) ^ (γ - 1)))) s = 0 := by
    intro s hs
    rw [eulerδ_congr_Ioo hstep2 s hs]
    simp [eulerδ]
  intro t ht
  show hadInt (β * (2 - α))
      (eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) (fun s => (Real.log s) ^ (γ - 1))))) t = 0
  rw [hadInt_congr_Ioo ht.1.le (fun s hs => hstep3 s (Set.Ioo_subset_Ioo le_rfl ht.2.le hs))]
  simp [hadInt]

/-- **A5.** `ᴴD^{α-1,β}[(log t)^{γ-1}] = Γ(γ)/Γ(κ+1)·(log t)^κ` on `Ioo 1 e` (`κ = β(2-α)`).
The inner integral gives `Γ(γ)·log t`, `δ` of that is the constant `Γ(γ)`, and `ᴴI^κ` of a
constant is `Γ(γ)·(log t)^κ/Γ(κ+1)`. -/
theorem hhD1_logRpow_eq {α β γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ0 : 0 < γ)
    (hp : 0 < (2 - α) * (1 - β)) (hκ0 : 0 < β * (2 - α)) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hhD1 α β (fun s => (Real.log s) ^ (γ - 1)) t
      = Real.Gamma γ / Real.Gamma (β * (2 - α) + 1) * (Real.log t) ^ (β * (2 - α)) := by
  have hstep1 := hadInt_2γ_logRpow hγeq hγ0 hp
  have hstep2 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) (fun s => (Real.log s) ^ (γ - 1))) t = Real.Gamma γ := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    rw [eulerδ_congr_Ioo hstep1 t ht]
    have hd : HasDerivAt (fun s => Real.Gamma γ * Real.log s) (Real.Gamma γ * t⁻¹) t :=
      (Real.hasDerivAt_log (ne_of_gt htpos)).const_mul (Real.Gamma γ)
    unfold eulerδ
    rw [hd.deriv, show t * (Real.Gamma γ * t⁻¹) = Real.Gamma γ * (t * t⁻¹) by ring,
        mul_inv_cancel₀ (ne_of_gt htpos), mul_one]
  intro t ht
  show hadInt (β * (2 - α)) (eulerδ (hadInt ((2 - α) * (1 - β)) (fun s => (Real.log s) ^ (γ - 1)))) t
      = Real.Gamma γ / Real.Gamma (β * (2 - α) + 1) * (Real.log t) ^ (β * (2 - α))
  rw [hadInt_congr_Ioo ht.1.le (fun s hs => hstep2 s (Set.Ioo_subset_Ioo le_rfl ht.2.le hs))]
  have hfe : (fun _ : ℝ => Real.Gamma γ)
      = fun s => Real.Gamma γ * (Real.log s) ^ ((1 : ℝ) - 1) := by
    funext s; rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one]
  rw [hfe, hadInt_const_mul _ _ ht.1.le, hadInt_rpow_log hκ0 one_pos ht.1, Real.Gamma_one,
      show β * (2 - α) + 1 - 1 = β * (2 - α) by ring]
  ring

end HadamardFc
