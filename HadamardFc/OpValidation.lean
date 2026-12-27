import HadamardFc.OpSelfMap
import HadamardFc.OpLinear

/-!
# Validation: boundary conditions at a fixed point (Phase 3.9) [MAIN, approved]

A fixed point `p = (u, v)` of `Fop` satisfies the original multi-point boundary conditions (1.2):

  `u(1) = 0`,   `u(e) = Σᵢ λᵢ (I^{δᵢ} v)(θᵢ)`,
  `v(1) = 0`,   `v(e) = Σⱼ μⱼ (I^{σⱼ} u)(ηⱼ)`,

with the boundary integrals being plain Riemann–Liouville from base `1`.  This pins the
`X₁/X₂/A/B/Δ` algebra of the operator against the problem's data: the `u(e)` identity holds
*precisely because* `Δ = 1 − A·B` (hence the `hΔ` hypothesis).

The algebraic heart is factored into `boundary_of_phi`, stated for arbitrary continuous
`u, v : ℝ → ℝ` satisfying the factored fixed-point identities `u = Φ₁(u,v,h₁,h₂)`,
`v = Φ₂(u,v,h₁,h₂)` on `[1,e]`.  Both `fixedPoint_boundary` (Phase 3.9, with `h₁,h₂` the
nonlinearities evaluated along `(u,v)`) and `lemma31_mpr` (Phase 5.3a, with `h₁,h₂` the linear
forcing) call it, so the `X₁/X₂/Δ` algebra is never re-derived.
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

/-- Algebraic core of the `u(e)` boundary identity. -/
lemma boundary_alg {X₁ X₂ c₁ c₂ Δ A B T S : ℝ} (hΔ : Δ ≠ 0) (hAB : Δ = 1 - A * B)
    (hX : X₁ = c₁ - c₂ - S) (hS : S = (X₂ + B * X₁) / Δ * A - T) :
    1 / Δ * (X₁ + A * X₂) - c₁ + c₂ = T := by
  have hXS : X₁ = c₁ - c₂ - ((X₂ + B * X₁) / Δ * A - T) := by rw [← hS]; exact hX
  field_simp [hΔ] at hXS ⊢
  linear_combination hXS - X₁ * hAB

/-- Algebraic core of the `v(e)` boundary identity. -/
lemma boundary_alg₂ {X₁ X₂ c₁ c₂ Δ A B T S : ℝ} (hΔ : Δ ≠ 0) (hAB : Δ = 1 - A * B)
    (hX : X₂ = c₁ - c₂ - S) (hS : S = (X₁ + A * X₂) / Δ * B - T) :
    1 / Δ * (X₂ + B * X₁) - c₁ + c₂ = T := by
  have hXS : X₂ = c₁ - c₂ - ((X₁ + A * X₂) / Δ * B - T) := by rw [← hS]; exact hX
  field_simp [hΔ] at hXS ⊢
  linear_combination hXS - X₂ * hAB

namespace BVPData
variable (P : BVPData)

/-- `0 < γ₁ − 1` (strict, since `α₁ > 1`). -/
lemma sub_one_γ₁_pos : 0 < P.γ₁ - 1 := by
  obtain ⟨h1, h2⟩ := P.hα₁; obtain ⟨h3, h4⟩ := P.hβ₁
  unfold γ₁; nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ 2 - P.α₁)]

/-- `0 < γ₂ − 1`. -/
lemma sub_one_γ₂_pos : 0 < P.γ₂ - 1 := by
  obtain ⟨h1, h2⟩ := P.hα₂; obtain ⟨h3, h4⟩ := P.hβ₂
  unfold γ₂; nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ 2 - P.α₂)]

/-- **Core boundary algebra (factored).** Any `u, v : ℝ → ℝ`, continuous on `[1,e]`, satisfying the
factored fixed-point identities `u = Φ₁(u,v,h₁,h₂)`, `v = Φ₂(u,v,h₁,h₂)` on `[1,e]` meet the
multi-point Riemann–Liouville boundary conditions (1.2). The `u(e)`/`v(e)` identities hold because
`Δ = 1 − A·B` (`boundary_alg`/`boundary_alg₂`). Shared by `fixedPoint_boundary` and `lemma31_mpr`. -/
theorem boundary_of_phi (hΔ : P.Δ ≠ 0) {u v h₁ h₂ : ℝ → ℝ}
    (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hvcont : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hu : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp 1), u x = P.Φ₁ u v h₁ h₂ x)
    (hv : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp 1), v x = P.Φ₂ u v h₁ h₂ x) :
      u 1 = 0
    ∧ u (Real.exp 1) = ∑ i, P.lam i * rlInt 1 (P.δ i) v (P.θ i)
    ∧ v 1 = 0
    ∧ v (Real.exp 1) = ∑ j, P.mu j * rlInt 1 (P.σ j) u (P.η j) := by
  have hmem1 : (1 : ℝ) ∈ Set.Icc 1 (Real.exp 1) := ⟨le_refl _, one_le_exp_one⟩
  have hmeme : (Real.exp 1) ∈ Set.Icc 1 (Real.exp 1) := ⟨one_le_exp_one, le_refl _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- u(1) = 0
    rw [hu 1 hmem1]
    unfold Φ₁
    rw [Real.log_one, Real.zero_rpow P.sub_one_γ₁_pos.ne', hadInt_self, hadInt_self]
    ring
  · -- u(e) = Σ λ_i (I^{δ_i} v)(θ_i)
    set C := (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂) / P.Δ with hCdef
    have hper : ∀ i : Fin P.n,
        P.lam i * rlInt 1 (P.δ i)
          (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i)
        = C * (P.lam i * rlInt 1 (P.δ i) (fun s => (Real.log s) ^ (P.γ₂ - 1)) (P.θ i))
          - P.lam i * rlInt 1 (P.δ i) v (P.θ i) := by
      intro i
      have hθ1 : (1 : ℝ) ≤ P.θ i := (P.hθ i).1
      have hsub : Set.Icc 1 (P.θ i) ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hθ i).2
      have e1 : rlInt 1 (P.δ i)
            (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i)
          = rlInt 1 (P.δ i) (fun s => C * (Real.log s) ^ (P.γ₂ - 1) - v s) (P.θ i) := by
        refine rlInt_congr hθ1 (fun s hs => ?_)
        have hvs := hv s (hsub hs)
        unfold Φ₂ at hvs
        rw [hCdef]
        linear_combination hvs
      rw [e1, rlInt_sub (P.hδ i) hθ1
            (((continuousOn_logpow P.one_le_γ₂).const_mul C).mono hsub)
            (hvcont.mono hsub),
          rlInt_const_mul C (fun s => (Real.log s) ^ (P.γ₂ - 1))]
      ring
    have hS1 : (∑ i, P.lam i * rlInt 1 (P.δ i)
          (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i))
        = C * P.A - ∑ i, P.lam i * rlInt 1 (P.δ i) v (P.θ i) := by
      rw [Finset.sum_congr rfl (fun i _ => hper i), Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hu (Real.exp 1) hmeme]
    unfold Φ₁
    rw [Real.log_exp, Real.one_rpow]
    exact boundary_alg hΔ rfl rfl (by rw [hCdef] at hS1; rw [hS1])
  · -- v(1) = 0
    rw [hv 1 hmem1]
    unfold Φ₂
    rw [Real.log_one, Real.zero_rpow P.sub_one_γ₂_pos.ne', hadInt_self, hadInt_self]
    ring
  · -- v(e) = Σ μ_j (I^{σ_j} u)(η_j)
    set C := (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂) / P.Δ with hCdef
    have hper : ∀ j : Fin P.m,
        P.mu j * rlInt 1 (P.σ j)
          (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j)
        = C * (P.mu j * rlInt 1 (P.σ j) (fun s => (Real.log s) ^ (P.γ₁ - 1)) (P.η j))
          - P.mu j * rlInt 1 (P.σ j) u (P.η j) := by
      intro j
      have hη1 : (1 : ℝ) ≤ P.η j := (P.hη j).1
      have hsub : Set.Icc 1 (P.η j) ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hη j).2
      have e1 : rlInt 1 (P.σ j)
            (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j)
          = rlInt 1 (P.σ j) (fun s => C * (Real.log s) ^ (P.γ₁ - 1) - u s) (P.η j) := by
        refine rlInt_congr hη1 (fun s hs => ?_)
        have hus := hu s (hsub hs)
        unfold Φ₁ at hus
        rw [hCdef]
        linear_combination hus
      rw [e1, rlInt_sub (P.hσ j) hη1
            (((continuousOn_logpow P.one_le_γ₁).const_mul C).mono hsub)
            (hucont.mono hsub),
          rlInt_const_mul C (fun s => (Real.log s) ^ (P.γ₁ - 1))]
      ring
    have hS2 : (∑ j, P.mu j * rlInt 1 (P.σ j)
          (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j))
        = C * P.B - ∑ j, P.mu j * rlInt 1 (P.σ j) u (P.η j) := by
      rw [Finset.sum_congr rfl (fun j _ => hper j), Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hv (Real.exp 1) hmeme]
    unfold Φ₂
    rw [Real.log_exp, Real.one_rpow]
    exact boundary_alg₂ hΔ rfl rfl (by rw [hCdef] at hS2; rw [hS2])

/-- **Phase 3.9 (validation).** A fixed point of `Fop` satisfies the boundary conditions (1.2).
Thin wrapper: the fixed-point identities feed the factored `boundary_of_phi`. -/
theorem fixedPoint_boundary (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} (hf : JointCont f) (hg : JointCont g)
    {p : Pair} (hp : P.Fop f g hf hg p = p) :
      ext p.fst 1 = 0
    ∧ ext p.fst (Real.exp 1) = ∑ i, P.lam i * rlInt 1 (P.δ i) (ext p.snd) (P.θ i)
    ∧ ext p.snd 1 = 0
    ∧ ext p.snd (Real.exp 1) = ∑ j, P.mu j * rlInt 1 (P.σ j) (ext p.fst) (P.η j) := by
  have hpf : (P.Fop f g hf hg p).fst = p.fst := congrArg WithLp.fst hp
  have hps : (P.Fop f g hf hg p).snd = p.snd := congrArg WithLp.snd hp
  have hfix1 : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp 1),
      ext p.fst x = P.Φ₁ (ext p.fst) (ext p.snd)
        (fun s => f s (ext p.fst s) (ext p.snd s))
        (fun s => g s (ext p.fst s) (ext p.snd s)) x := by
    intro x hx
    have key := P.Fop_fst_apply f g hf hg p ⟨x, hx⟩
    rw [hpf] at key
    rw [ext_of_mem p.fst hx, key]; rfl
  have hfix2 : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp 1),
      ext p.snd x = P.Φ₂ (ext p.fst) (ext p.snd)
        (fun s => f s (ext p.fst s) (ext p.snd s))
        (fun s => g s (ext p.fst s) (ext p.snd s)) x := by
    intro x hx
    have key := P.Fop_snd_apply f g hf hg p ⟨x, hx⟩
    rw [hps] at key
    rw [ext_of_mem p.snd hx, key]; rfl
  exact P.boundary_of_phi hΔ (continuousOn_ext p.fst) (continuousOn_ext p.snd) hfix1 hfix2

end BVPData
end HadamardFc
