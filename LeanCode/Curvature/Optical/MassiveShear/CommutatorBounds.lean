import Curvature.Optical.MassiveShear.Commutators
import Curvature.Optical.MassiveShear.NormalBounds

/-!
# The norms of the projected commutators

The two norm bounds of `st:a19-massive-shear:commutators`. Every term is the action of an array in
the derivative slot or in one tensor slot, so its square-sum norm is at most a product of norms.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open Chart (Form Lin)
open Function (update)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}
include hp hθ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ in
private theorem update_comp (e : Index → ℝ × E) (x : Fin r → Index) (i : Fin r) (c : Index) :
    update (e ∘ x) i (e c) = e ∘ update x i c := (Function.comp_update e x i c).symm

/-- A screen vector in one slot, in an orthonormal pair. -/
private theorem slot_sum {e : Index → ℝ × E} (h : P.ScreenPair p θ e)
    (T : (ℝ × E) [×r]→L[ℝ] ℝ) (x : Fin r → Index) (i : Fin r) {X : ℝ × E}
    (hX : P.proj p θ X = X) : T (update (e ∘ x) i X) =
      ∑ c, D.metric p X (e c) * T (e ∘ update x i c) := by
  conv_lhs => rw [h.expand hp hθ hX]
  rw [← ContinuousMultilinearMap.toContinuousLinearMap_apply,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul,ContinuousMultilinearMap.toContinuousLinearMap_apply,update_comp,smul_eq_mul]

/-- An endomorphism of the screen in one slot, in an orthonormal pair. -/
private theorem slot_endo {e : Index → ℝ × E} (h : P.ScreenPair p θ e)
    (T : (ℝ × E) [×r]→L[ℝ] ℝ) (x : Fin r → Index) (i : Fin r) {Q : (ℝ × E) →L[ℝ] (ℝ × E)}
    (hQ : ∀ Y, P.proj p θ (Q Y) = Q Y) : T (update (e ∘ x) i (Q ((e ∘ x) i))) =
      ∑ c, D.metric p (e c) (Q (e (x i))) * T (e ∘ update x i c) := by
  refine (slot_sum hp hθ h T x i (hQ _)).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [show D.metric p (Q ((e ∘ x) i)) (e c) = D.metric p (e c) (Q ((e ∘ x) i)) from
    (P.laws hp hθ).symm _ _]
  rfl

/-- The derivative along a screen covector, in an orthonormal pair. -/
private theorem front_sum {e : Index → ℝ × E} (h : P.ScreenPair p θ e)
    (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) {a : (ℝ × E) →L[ℝ] ℝ}
    (ha : ∀ X, a (P.proj p θ X) = a X) (m : Fin r → ℝ × E) :
    P.DP θ T p (D.sharp p a) m =
      ∑ c, a (e c) * P.nabla θ T p (Fin.cons (e c) m : Fin (r+1) → ℝ × E) := by
  have hd (Y : ℝ × E) : P.DP θ T p Y = ((pullL (P.proj p θ)).comp
      (D.covT p fun p' => AngularGeometry.pull (P.proj p' θ) (T p'))) Y := rfl
  rw [h.sharp hp hθ ha,hd,map_sum,_root_.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul,nabla_apply,Fin.cons_zero,Fin.tail_cons,h.fix hp hθ]
  rfl

/-- `|[D_Z,d_P]F| ≤ |K_Z||d_P F| + m(√2|r_Z| + 2|C_Z||C_P|)|F|`. -/
theorem radialCommutator_le (hv : D.Vacuum) (hF : P.ScreenField F) :
    P.size p θ (radialCommutator P F p θ) ≤
      P.size p θ (two (KZ P p θ)) * P.size p θ (P.nabla θ (fun p => F p θ) p) +
        r * (√2 * P.size p θ (one (rZ P p θ)) + 2 * radialSize P p θ * normalSize P p θ) *
          P.size p θ (F p θ) := by
  have h := somePair_pair (P := P) hp hθ
  have hL := P.laws hp hθ
  have hJ := JZ_le (P := P) hp hθ
  set e := P.somePair p θ with he
  set S : Index → Index → Index → ℝ := fun a c j => D.metric p (e c) (JZ P p θ (e a) (e j)) with hS
  have hK (a : Index) (X : ℝ × E) : KZ P p θ (e a) (P.proj p θ X) = KZ P p θ (e a) X :=
    congrArg (P.b p θ * ·) (hL.theta_proj_right (e a) X)
  have hc (a : Index) (x : Fin r → Index) :
      radialCommutator P F p θ (Fin.cons (e a) (e ∘ x) : Fin (r+1) → ℝ × E) =
        -(∑ c, KZ P p θ (e a) (e c) * P.nabla θ (fun p => F p θ) p
          (Fin.cons (e c) (e ∘ x) : Fin (r+1) → ℝ × E)) +
          -∑ i, ∑ c, S a c (x i) * F p θ (e ∘ update x i c) := by
    rw [radialCommutator_apply hp hθ hv hF,sub_eq_add_neg,Fin.cons_zero,Fin.tail_cons,
      front_sum hp hθ h _ (hK a)]
    refine congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [Fin.cons_succ]
    exact slot_endo hp hθ h (F p θ) x i (JZ_mem hp hθ (e a))
  have h₁ : pairLength (fun a (x : Fin r → Index) => ∑ c, KZ P p θ (e a) (e c) *
      P.nabla θ (fun p => F p θ) p (Fin.cons (e c) (e ∘ x) : Fin (r+1) → ℝ × E)) ≤
        P.size p θ (two (KZ P p θ)) * P.size p θ (P.nabla θ (fun p => F p θ) p) := by
    rw [h.size_two hp hθ,h.size hp hθ]
    exact front_le e (fun a c => KZ P p θ (e a) (e c)) _
  have h₂ (i : Fin r) : pairLength (fun a (x : Fin r → Index) =>
      ∑ c, S a c (x i) * F p θ (e ∘ update x i c)) ≤
        (√2 * P.size p θ (one (rZ P p θ)) + 2 * radialSize P p θ * normalSize P p θ) *
          P.size p θ (F p θ) := by
    refine (slot_le e S i (F p θ)).trans ?_
    rw [← h.size hp hθ]
    exact mul_le_mul_of_nonneg_right hJ (P.size_nonneg _)
  rw [h.size hp hθ (radialCommutator P F p θ),frameLength_cons]
  simp only [hc]
  refine (pairLength_add _ _).trans ?_
  rw [pairLength_neg,pairLength_neg]
  refine add_le_add h₁ ((pairLength_sum _ _).trans ((Finset.sum_le_sum fun i _ => h₂ i).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (mul_assoc _ _ _).symm

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ)

/-- `|[D_ω,d_P]F| ≤ |A||D_N F| + 2m|Θ||A||F|`. -/
theorem angularCommutator_le (hF : P.ScreenField F) :
    P.size p θ (angularCommutator P F p θ ϑ) ≤
      √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
          P.size p θ (P.DP θ (fun p => F p θ) p (P.N p θ)) +
        2 * r * P.size p θ (two (P.jet p θ).theta) * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
          P.size p θ (F p θ) := by
  have h := somePair_pair (P := P) hp hθ
  have hL := P.laws hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have hsym (X Y : ℝ × E) : D.metric p X Y = D.metric p Y X := hL.symm X Y
  set e := P.somePair p θ with he
  set A := P.W p θ ϑ with hA
  let α : Index → ℝ := fun c => D.metric p A (e c)
  let Q : Index → Index → ℝ := fun a c => (P.jet p θ).theta (e a) (e c)
  have hα : √(∑ c, α c ^ 2) = √(D.metric p A A) := h.length hp hθ hW
  have hQ : √(∑ a, ∑ c, Q a c ^ 2) = P.size p θ (two (P.jet p θ).theta) :=
    (h.size_two hp hθ _).symm
  have hs (a : Index) : P.proj p θ (D.sharp p ((P.jet p θ).theta (e a))) =
      D.sharp p ((P.jet p θ).theta (e a)) := hL.sharp_proj fun X => hL.theta_proj_right (e a) X
  have hc (a : Index) (x : Fin r → Index) :
      angularCommutator P F p θ ϑ (Fin.cons (e a) (e ∘ x) : Fin (r+1) → ℝ × E) =
        -(α a * P.DP θ (fun p => F p θ) p (P.N p θ) (e ∘ x)) +
          ((∑ i, ∑ c, Q a c * α (x i) * F p θ (e ∘ update x i c)) +
            -∑ i, ∑ c, Q a (x i) * α c * F p θ (e ∘ update x i c)) := by
    rw [angularCommutator_apply hp hθ ϑ hF,Fin.cons_zero,Fin.tail_cons,← sub_eq_add_neg (∑ i, _),
      ← Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·) (by rw [← hA,hsym (e a) A]) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.cons_succ,slot_sum hp hθ h _ x i (hs a),slot_sum hp hθ h _ x i hW,Finset.mul_sum,
      Finset.mul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun c _ => ?_)
      (Finset.sum_congr rfl fun c _ => ?_)
    · have h₁ : D.metric p (D.sharp p ((P.jet p θ).theta (e a))) (e c) = Q a c :=
        hL.sharp_pair _ _
      have h₂ : D.metric p ((e ∘ x) i) A = α (x i) := hsym (e (x i)) A
      rw [h₁,h₂]
      ring
    · exact (mul_assoc _ _ _).symm
  have h₁ : pairLength (fun a (x : Fin r → Index) =>
      α a * P.DP θ (fun p => F p θ) p (P.N p θ) (e ∘ x)) ≤
        √(D.metric p A A) * P.size p θ (P.DP θ (fun p => F p θ) p (P.N p θ)) := by
    rw [← hα,h.size hp hθ,frameLength_eq,← Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _),pairLength,Finset.sum_mul_sum]
    exact (congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
      mul_pow _ _ _)).le
  have h₂ (i : Fin r) : pairLength (fun a (x : Fin r → Index) =>
      ∑ c, Q a c * α (x i) * F p θ (e ∘ update x i c)) ≤
        P.size p θ (two (P.jet p θ).theta) * √(D.metric p A A) * P.size p θ (F p θ) := by
    refine (slot_le e (fun a c j => Q a c * α j) i (F p θ)).trans ?_
    rw [← h.size hp hθ,arrayLength_mul',hQ,hα]
  have h₃ (i : Fin r) : pairLength (fun a (x : Fin r → Index) =>
      ∑ c, Q a (x i) * α c * F p θ (e ∘ update x i c)) ≤
        P.size p θ (two (P.jet p θ).theta) * √(D.metric p A A) * P.size p θ (F p θ) := by
    refine (slot_le e (fun a c j => Q a j * α c) i (F p θ)).trans ?_
    rw [← h.size hp hθ,arrayLength_mul,hQ,hα]
  rw [h.size hp hθ (angularCommutator P F p θ ϑ),frameLength_cons]
  simp only [hc]
  refine (pairLength_add _ _).trans ?_
  rw [pairLength_neg]
  refine add_le_add h₁ ((pairLength_add _ _).trans ?_)
  rw [pairLength_neg]
  refine (add_le_add ((pairLength_sum _ _).trans (Finset.sum_le_sum fun i _ => h₂ i))
    ((pairLength_sum _ _).trans (Finset.sum_le_sum fun i _ => h₃ i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Curvature.Optical.MassiveShear
