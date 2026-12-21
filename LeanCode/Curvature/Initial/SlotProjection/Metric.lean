import Curvature.Geometry.MetricDefinitions.Pairing

/-!
# Orthogonal projection on arbitrary slots of mixed tensors

Lemma 53.1 (`st:xb-067:slot-projection`). Work with the metric lowering
map so the argument applies to tangent fibres. The projection preserves
the pairing of a projected tensor with any other tensor when the same
slots in the latter are projected. This gives the bound by expanding
the square of the discarded part.
-/

open Module
noncomputable section

namespace Curvature.Initial.SlotProjection

open Tensor

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {r s : ℕ}

def orthogonal (L : E ≃ₗ[ℝ] Dual ℝ E) (N : E) : Module.End ℝ E :=
  LinearMap.id - (L N).smulRight N

theorem orthogonal_apply (L : E ≃ₗ[ℝ] Dual ℝ E) (N x : E) :
    orthogonal L N x = x - L N x • N := rfl

/-- Only indices in the chosen set receive the projection. -/
def selected (P : Module.End ℝ E) (A : Finset (Fin r)) (i : Fin r) : Module.End ℝ E :=
  if i ∈ A then P else LinearMap.id

/-- Project the vector factors in A and the covector factors in B. -/
def project (P : Module.End ℝ E) (A : Finset (Fin r)) (B : Finset (Fin s)) :
    Module.End ℝ (Tensor E r s) :=
  TensorProduct.map (PiTensorProduct.map (selected P A))
    (PiTensorProduct.map fun j => (selected P B j).dualMap)

variable (P : Module.End ℝ E) (A : Finset (Fin r)) (B : Finset (Fin s))

theorem project_elementary (v : Fin r → E) (w : Fin s → Dual ℝ E) :
    project P A B (elementary v w) =
      elementary (fun i => selected P A i (v i))
        (fun j => (selected P B j).dualMap (w j)) := by
  simp [project,elementary,PiTensorProduct.map_tprod]

variable [FiniteDimensional ℝ E]

/-- Evaluation inserts the transpose on upper arguments and the original
projection on lower arguments. -/
theorem evaluate_project (F : Tensor E r s) (u : Fin r → Dual ℝ E) (z : Fin s → E) :
    evaluate u z (project P A B F) =
      evaluate (fun i => (selected P A i).dualMap (u i))
        (fun j => selected P B j (z j)) F := by
  induction F using Tensor.induction (finBasis ℝ E) with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c a ha => simp only [map_smul,ha]
  | elem v w => rw [project_elementary,evaluate_elementary,evaluate_elementary]; rfl

variable {L : E ≃ₗ[ℝ] Dual ℝ E} {N : E}

omit [FiniteDimensional ℝ E] in
theorem orthogonal_sq (hs : ∀ x y, L x y = L y x) (hN : L N N = 1) (x : E) :
    L (orthogonal L N x) (orthogonal L N x) = L x x - (L N x) ^ 2 := by
  simp only [orthogonal_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,hN,hs x N]
  ring

omit [FiniteDimensional ℝ E] in
private theorem upper_pair (hs : ∀ x y, L x y = L y x) (hN : L N N = 1)
    (i : Fin r) (x y : E) :
    L (selected (orthogonal L N) A i x) (selected (orthogonal L N) A i y) =
      L (selected (orthogonal L N) A i x) y := by
  unfold selected
  split
  · have hh : L (orthogonal L N x) N = 0 := by
      rw [orthogonal_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
        smul_eq_mul,hN,mul_one,hs x N,sub_self]
    rw [orthogonal_apply L N y,map_sub,map_smul,hh,smul_zero,sub_zero]
  · rfl

omit [FiniteDimensional ℝ E] in
private theorem lower_pair (hN : L N N = 1) (j : Fin s) (x y : Dual ℝ E) :
    (selected (orthogonal L N) B j).dualMap x
      (L.symm ((selected (orthogonal L N) B j).dualMap y)) =
      (selected (orthogonal L N) B j).dualMap x (L.symm y) := by
  unfold selected
  split
  · have h : L.symm ((orthogonal L N).dualMap y) = L.symm y - y N • N := by
      apply L.injective
      rw [LinearEquiv.apply_symm_apply,map_sub,map_smul,LinearEquiv.apply_symm_apply]
      ext z
      change y (orthogonal L N z) = _
      rw [orthogonal_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
        smul_eq_mul,smul_eq_mul,mul_comm]
    have hz : (orthogonal L N).dualMap x N = 0 := by
      change x (orthogonal L N N) = 0
      rw [orthogonal_apply,hN,one_smul,sub_self,map_zero]
    rw [h,map_sub,map_smul,hz,smul_zero,sub_zero]
  · rfl

theorem project_pair (hs : ∀ x y, L x y = L y x) (hN : L N N = 1)
    (F G : Tensor E r s) :
    metricPair L r s (project (orthogonal L N) A B F) (project (orthogonal L N) A B G) =
      metricPair L r s (project (orthogonal L N) A B F) G := by
  induction F using Tensor.induction (finBasis ℝ E) with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul c a ha => simp only [map_smul,LinearMap.smul_apply,ha]
  | elem v w =>
    induction G using Tensor.induction (finBasis ℝ E) with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | smul c a ha => simp only [map_smul,ha]
    | elem u z =>
      rw [project_elementary,project_elementary,metricPair_elementary,metricPair_elementary]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i _ => upper_pair A hs hN i (v i) (u i))
        (Finset.prod_congr rfl fun j _ => lower_pair B hN j (w j) (z j))

theorem project_pair_le (hs : ∀ x y, L x y = L y x) (hp : ∀ x, x ≠ 0 → 0 < L x x)
    (hN : L N N = 1) (F : Tensor E r s) :
    let G := project (orthogonal L N) A B F
    metricPair L r s G G ≤ metricPair L r s F F := by
  intro G
  obtain ⟨hsymm,hpos⟩ := metricPair_riemannian hs hp r s
  have hn : 0 ≤ metricPair L r s (F - G) (F - G) := by
    by_cases h : F - G = 0
    · simp [h]
    · exact (hpos _ h).le
  have he : metricPair L r s G G = metricPair L r s G F := project_pair A B hs hN F F
  simp only [map_sub,LinearMap.sub_apply] at hn
  rw [hsymm F G,← he] at hn
  linarith

theorem project_le (hs : ∀ x y, L x y = L y x) (hp : ∀ x, x ≠ 0 → 0 < L x x)
    (hN : L N N = 1) (F : Tensor E r s) :
    metricNorm L (project (orthogonal L N) A B F) ≤ metricNorm L F :=
  Real.sqrt_le_sqrt (project_pair_le A B hs hp hN F)

end Curvature.Initial.SlotProjection
