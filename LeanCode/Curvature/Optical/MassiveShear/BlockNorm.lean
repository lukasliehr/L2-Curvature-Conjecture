import Curvature.Optical.MassiveShear.BlockCommutators
import Curvature.Optical.AngularGeometry.SlabRules

/-!
# The norm and the components of the block contraction

For `st:a19-massive-shear:commutators`. In an orthonormal pair of the screen the trace-free part is
an orthogonal projection and the partial trace has norm at most `√2`, so the contraction of the pair
of derivative arrays has norm at most two. Its components are those of the operator `block₂`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Index → ℝ × E}
    (h : P.ScreenPair p θ e)
include hp hθ h

/-- The contraction of the first two slots in an orthonormal pair. -/
theorem contract_pair {S : (ℝ × E) [×(r+2)]→L[ℝ] ℝ} (hS : AngularGeometry.pull (P.proj p θ) S = S)
    (m : Fin r → ℝ × E) : D.contract p 0 0 S m =
      ∑ b, S (Fin.cons (e b) (Fin.cons (e b) m : Fin (r+1) → ℝ × E) : Fin (r+2) → ℝ × E) := by
  rw [contract_frame hp hθ (h.proj hp hθ) hS]
  refine Finset.sum_congr rfl fun b _ => congrArg S ?_
  rw [Fin.insertNth_zero',Fin.insertNth_zero']

/-- The symmetric trace-free part in an orthonormal pair. -/
theorem stf_pair {T : (ℝ × E) [×2]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T)
    (a c : Index) :
    (P.jet p θ).stf T ![e a,e c] =
      (T ![e a,e c] + T ![e c,e a] - if a = c then ∑ b, T ![e b,e b] else 0) / 2 := by
  have h₁ : contr (P.jet p θ).g 0 0 T ![] = ∑ b, T ![e b,e b] := by
    refine (contract_pair hp hθ h hT ![]).trans (Finset.sum_congr rfl fun b _ => congrArg T ?_)
    funext i
    fin_cases i <;> rfl
  have h₂ : (P.jet p θ).gamma (e a) (e c) = if a = c then 1 else 0 := by
    rw [Jet.gamma_apply]
    exact (congrArg₂ (fun X Y => D.metric p X Y) (h.fix hp hθ a) (h.fix hp hθ c)).trans (h.pair a c)
  rw [Jet.stf,h₁]
  simp only [smul_apply,sub_apply,add_apply,swap_apply,two_apply]
  change 2⁻¹ * (T ![e a,e c] + T ![e c,e a] -
    (∑ b, T ![e b,e b]) * (P.jet p θ).gamma (e a) (e c)) = _
  rw [h₂]
  split_ifs <;> ring

theorem size_sq_two (T : (ℝ × E) [×2]→L[ℝ] ℝ) :
    P.size p θ T ^ 2 = ∑ a, ∑ c, T ![e a,e c] ^ 2 := by
  have := h.size_two hp hθ (untwo T)
  rw [two_untwo] at this
  rw [this,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [untwo_apply]

/-- The trace-free part does not increase the norm. -/
theorem stf_le {T : (ℝ × E) [×2]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T) :
    P.size p θ ((P.jet p θ).stf T) ^ 2 ≤ P.size p θ T ^ 2 := by
  rw [size_sq_two hp hθ h,size_sq_two hp hθ h]
  simp only [stf_pair hp hθ h hT,Fin.sum_univ_two]
  norm_num
  nlinarith [sq_nonneg (T ![e 0,e 0] + T ![e 1,e 1]),sq_nonneg (T ![e 0,e 1] - T ![e 1,e 0])]

/-- The partial trace has norm at most `√2`. -/
theorem contract_le {S : (ℝ × E) [×(r+2)]→L[ℝ] ℝ} (hS : AngularGeometry.pull (P.proj p θ) S = S) :
    P.size p θ (D.contract p 0 0 S) ^ 2 ≤ 2 * P.size p θ S ^ 2 := by
  rw [h.size hp hθ,h.size hp hθ,frameLength_sq,frameLength_slot e 0,sum_slot 0,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [contract_pair hp hθ h hS]
  have hc (a b : Index) : ((0 : Fin (r+2)).insertNth (e a)
      (e ∘ ((0 : Fin (r+1)).insertNth b x : Fin (r+1) → Index)) : Fin (r+2) → ℝ × E) =
        Fin.cons (e a) (Fin.cons (e b) (e ∘ x) : Fin (r+1) → ℝ × E) := by
    rw [compose_insert,Fin.insertNth_zero',Fin.insertNth_zero']
  simp only [hc,Fin.sum_univ_two]
  nlinarith [sq_nonneg (S (Fin.cons (e 0) (Fin.cons (e 0) (e ∘ x) : Fin (r+1) → ℝ × E)) -
    S (Fin.cons (e 1) (Fin.cons (e 1) (e ∘ x) : Fin (r+1) → ℝ × E))),
    sq_nonneg (S (Fin.cons (e 0) (Fin.cons (e 1) (e ∘ x) : Fin (r+1) → ℝ × E))),
    sq_nonneg (S (Fin.cons (e 1) (Fin.cons (e 0) (e ∘ x) : Fin (r+1) → ℝ × E)))]

/-- The contraction from the pair of derivative arrays to the block has norm at most two. -/
theorem contraction_le {S : (ℝ × E) [×3]→L[ℝ] ℝ} {T : (ℝ × E) [×2]→L[ℝ] ℝ}
    (hS : AngularGeometry.pull (P.proj p θ) S = S) (hT : AngularGeometry.pull (P.proj p θ) T = T) :
    √(P.size p θ (contraction P p θ S T).1 ^ 2 + P.size p θ (contraction P p θ S T).2 ^ 2) ≤
      2 * √(P.size p θ S ^ 2 + P.size p θ T ^ 2) := by
  have h₁ : P.size p θ (contraction P p θ S T).1 = √2 * P.size p θ ((P.jet p θ).stf T) := by
    change P.size p θ (√2 • -(P.jet p θ).stf T) = _
    rw [P.size_smul,P.size_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h₂ : P.size p θ (contraction P p θ S T).2 = √2 * P.size p θ (D.contract p 0 0 S) := by
    change P.size p θ (√2 • D.contract p 0 0 S) = _
    rw [P.size_smul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h₃ := stf_le hp hθ h hT
  have h₄ := contract_le hp hθ h hS
  have h₅ : (√2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (2:ℝ) = √(2^2) by rw [Real.sqrt_sq (by norm_num)],← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [h₁,h₂,mul_pow,mul_pow,h₅]
  nlinarith [sq_nonneg (P.size p θ T)]

omit h in
theorem radialCommutator_screen (F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ) :
    AngularGeometry.pull (P.proj p θ) (radialCommutator P F p θ) = radialCommutator P F p θ := by
  ext m
  change P.DP θ _ p _ (fun i => P.proj p θ (m i)) - P.nabla θ _ p (fun i => P.proj p θ (m i)) = _
  rw [DP_proj hp hθ,nabla_proj hp hθ]
  rfl

omit h in
theorem angularCommutator_screen (ϑ : TangentSpace 𝓘(ℝ,G) θ)
    (F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ) :
    AngularGeometry.pull (P.proj p θ) (angularCommutator P F p θ ϑ) =
      angularCommutator P F p θ ϑ := by
  ext m
  change P.dang p _ θ ϑ (fun i => P.proj p θ (m i)) -
    P.nabla θ _ p (fun i => P.proj p θ (m i)) = _
  rw [nabla_proj hp hθ]
  exact congrArg (· - _) (pull_proj hp hθ _ m)

/-- The first two components of `[D_Z,D](X,V)` and of `[D_ω,D](X,V)` are contractions of screen
tensors, so the previous bound applies to them. -/
theorem radial_block_le (X : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ)
    (V : ℝ × M → A → (ℝ × E) [×1]→L[ℝ] ℝ) :
    √(P.size p θ (contraction P p θ (radialCommutator P X p θ)
          (radialCommutator P V p θ)).1 ^ 2 +
        P.size p θ (contraction P p θ (radialCommutator P X p θ)
          (radialCommutator P V p θ)).2 ^ 2) ≤
      2 * √(P.size p θ (radialCommutator P X p θ) ^ 2 +
        P.size p θ (radialCommutator P V p θ) ^ 2) :=
  contraction_le hp hθ h (radialCommutator_screen hp hθ X) (radialCommutator_screen hp hθ V)

theorem angular_block_le (ϑ : TangentSpace 𝓘(ℝ,G) θ) (X : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ)
    (V : ℝ × M → A → (ℝ × E) [×1]→L[ℝ] ℝ) :
    √(P.size p θ (contraction P p θ (angularCommutator P X p θ ϑ)
          (angularCommutator P V p θ ϑ)).1 ^ 2 +
        P.size p θ (contraction P p θ (angularCommutator P X p θ ϑ)
          (angularCommutator P V p θ ϑ)).2 ^ 2) ≤
      2 * √(P.size p θ (angularCommutator P X p θ ϑ) ^ 2 +
        P.size p θ (angularCommutator P V p θ ϑ) ^ 2) :=
  contraction_le hp hθ h (angularCommutator_screen hp hθ ϑ X)
    (angularCommutator_screen hp hθ ϑ V)

/-! ### The components of the block -/

open Massive in
/-- In an orthonormal pair of the screen the contraction is the contraction `block₂.A` of the first
order operator of `st:hodge:operators`. -/
theorem block_symbol {S : (ℝ × E) [×3]→L[ℝ] ℝ} {T : (ℝ × E) [×2]→L[ℝ] ℝ}
    (hS : AngularGeometry.pull (P.proj p θ) S = S) (hT : AngularGeometry.pull (P.proj p θ) T = T)
    {g : Sobolev.Gradient 2 W₂}
    (h₁ : ∀ i a c, (g i).ofLp.1.val ![a,c] = (S ![e i,e a,e c] : ℂ))
    (h₂ : ∀ i a, (g i).ofLp.2 a = (T ![e i,e a] : ℂ)) :
    (∀ a c, (block₂.A g).ofLp.1.val ![a,c] = ((contraction P p θ S T).1 ![e a,e c] : ℂ)) ∧
      ∀ a, (block₂.A g).ofLp.2 a = ((contraction P p θ S T).2 ![e a] : ℂ) := by
  constructor
  · intro a c
    change (√2 : ℝ) • (div₂Star g).val ![a,c] = ((√2 * -(P.jet p θ).stf T ![e a,e c] : ℝ) : ℂ)
    rw [div₂Star_apply,stf_pair hp hθ h hT,h₂,h₂]
    simp only [h₂]
    split_ifs <;> push_cast <;> rfl
  · intro a
    change (√2 : ℝ) • div₂ g a = ((√2 * D.contract p 0 0 S ![e a] : ℝ) : ℂ)
    rw [div₂_apply,contract_pair hp hθ h hS]
    simp only [h₁]
    push_cast
    rfl

omit h in
/-- The derivative of a symmetric trace-free screen tensor is symmetric and trace-free. -/
theorem DP_traceFree {X : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ} (hX : P.ScreenField X)
    (hs : ∀ p : ℝ × M, p.1 ∈ J.carrier → (P.jet p θ).stf (X p θ) = X p θ) (Y : ℝ × E) :
    (P.jet p θ).stf (P.DP θ (fun p => X p θ) p Y) = P.DP θ (fun p => X p θ) p Y := by
  rw [← DP_stf hp hθ hX]
  exact congrArg (fun L => AngularGeometry.pull (P.proj p θ) (L Y))
    (D.covT_congr (fun q hq => congrArg (AngularGeometry.pull (P.proj q θ)) (hs q hq)) hp)

open Massive in
/-- The differential expression `D(X,V)` in an orthonormal pair is the contraction `block₂.A` of the
components of the pair of covariant derivatives. -/
theorem block_gradient {X : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ}
    {V : ℝ × M → A → (ℝ × E) [×1]→L[ℝ] ℝ} (hX : P.ScreenField X) (hV : P.ScreenField V)
    (hs : ∀ p : ℝ × M, p.1 ∈ J.carrier → (P.jet p θ).stf (X p θ) = X p θ) :
    ∃ g : Sobolev.Gradient 2 W₂,
      (∀ i a c, (g i).ofLp.1.val ![a,c] =
        (P.DP θ (fun p => X p θ) p (e i) ![e a,e c] : ℂ)) ∧
      (∀ i a, (g i).ofLp.2 a = (P.DP θ (fun p => V p θ) p (e i) ![e a] : ℂ)) ∧
      (∀ a c, (block₂.A g).ofLp.1.val ![a,c] =
        ((blockExpr P θ (fun p => X p θ) (fun p => V p θ) p).1 ![e a,e c] : ℂ)) ∧
      ∀ a, (block₂.A g).ofLp.2 a =
        ((blockExpr P θ (fun p => X p θ) (fun p => V p θ) p).2 ![e a] : ℂ) := by
  have hT (i : Index) := DP_traceFree hp hθ hX hs (e i)
  have hS (i : Index) : AngularGeometry.pull (P.proj p θ) (P.DP θ (fun p => X p θ) p (e i)) =
      P.DP θ (fun p => X p θ) p (e i) := ContinuousMultilinearMap.ext fun m => DP_proj hp hθ _ _ m
  let u (i : Index) : Hodge.Components ℂ 2 := WithLp.toLp 2 fun w =>
    (P.DP θ (fun p => X p θ) p (e i) ![e (w 0),e (w 1)] : ℂ)
  have hu (i : Index) : u i ∈ stf ℂ := by
    have hc (a c : Index) := stf_pair hp hθ h (hS i) a c
    simp only [hT] at hc
    refine ⟨fun a c => ?_,?_⟩
    · change ((P.DP θ (fun p => X p θ) p (e i) ![e a,e c] : ℝ) : ℂ) =
        ((P.DP θ (fun p => X p θ) p (e i) ![e c,e a] : ℝ) : ℂ)
      have h₁ := hc a c
      have h₂ := hc c a
      simp only [eq_comm (a := c)] at h₂
      exact congrArg _ (by linarith)
    · change ∑ a, ((P.DP θ (fun p => X p θ) p (e i) ![e a,e a] : ℝ) : ℂ) = 0
      have h₁ := hc 0 0
      have h₂ := hc 1 1
      rw [← Complex.ofReal_sum]
      simp only [Fin.sum_univ_two,if_true] at h₁ h₂ ⊢
      exact Complex.ofReal_eq_zero.mpr (by linarith)
  let g : Sobolev.Gradient 2 W₂ := WithLp.toLp 2 fun i => WithLp.toLp 2 (⟨u i,hu i⟩,
    WithLp.toLp 2 fun a => (P.DP θ (fun p => V p θ) p (e i) ![e a] : ℂ))
  have h₁ (i a c : Index) : (g i).ofLp.1.val ![a,c] =
      (P.nabla θ (fun p => X p θ) p ![e i,e a,e c] : ℂ) := by
    rw [nabla_apply]
    change ((P.DP θ (fun p => X p θ) p (e i) ![e a,e c] : ℝ) : ℂ) =
      ((P.DP θ (fun p => X p θ) p (P.proj p θ (e i)) ![e a,e c] : ℝ) : ℂ)
    rw [h.fix hp hθ]
  have h₂ (i a : Index) : (g i).ofLp.2 a = (P.nabla θ (fun p => V p θ) p ![e i,e a] : ℂ) := by
    rw [nabla_apply]
    change ((P.DP θ (fun p => V p θ) p (e i) ![e a] : ℝ) : ℂ) =
      ((P.DP θ (fun p => V p θ) p (P.proj p θ (e i)) ![e a] : ℝ) : ℂ)
    rw [h.fix hp hθ]
  exact ⟨g,fun _ _ _ => rfl,fun _ _ => rfl,
    block_symbol hp hθ h (hX.nabla.screen p hp θ hθ) (hV.nabla.screen p hp θ hθ) h₁ h₂⟩

end Curvature.Optical.MassiveShear
