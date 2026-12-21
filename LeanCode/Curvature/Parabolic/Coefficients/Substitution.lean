import Curvature.Parabolic.Coefficients.Slice
import Curvature.Parabolic.Coefficients.Time
import Curvature.Parabolic.Composition.Array

/-!
# Packed substitution on the graph ball

Use the radius of the actual exterior identity, which can be
smaller than the radius used for smooth parameter dependence.
The subtracted value vanishes for zero exterior slope. Matrix
and scalar extraction are contractions for the same Hilbert norm.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Composition (X Z VectorParam arrayConstant arrayConstant_one)
open Sobolev (Hs)
open Sobolev.Product (H4 four_gt)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

abbrev Packed := EuclideanSpace ℝ Five

def matrixH : H4 Packed →L[ℝ] H4 Mat :=
  (assemble 4 2 (Fin 2 × Fin 2)).comp (ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (.inl i)).comp (disassemble 4 2 Five))

def scalarH : H4 Packed →L[ℝ] H4 ℝ :=
  (ContinuousLinearMap.proj (.inr ())).comp (disassemble 4 2 Five)

theorem matrixH_apply (u : H4 Packed) (x : X) (j : Fin 2 × Fin 2) :
    rep (matrixH u) x j = rep u x (.inl j) := by
  change rep (assemble 4 2 (Fin 2 × Fin 2) (fun i => disassemble 4 2 Five u (.inl i))) x j = _
  rw [assemble_value four_gt,disassemble_value four_gt]

theorem scalarH_apply (u : H4 Packed) (x : X) :
    rep (scalarH u) x = rep u x (.inr ()) :=
  disassemble_value four_gt Five u x (.inr ())

theorem norm_sq (u : H4 Packed) : ‖u‖^2 = ‖matrixH u‖^2 + ‖scalarH u‖^2 := by
  rw [disassemble_norm_sq 4 2 Five u,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  change _ = ‖assemble 4 2 (Fin 2 × Fin 2) (fun i => disassemble 4 2 Five u (.inl i))‖^2 + _
  rw [assemble_norm_sq]
  rfl

theorem matrixH_le (u : H4 Packed) : ‖matrixH u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq u]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem scalarH_le (u : H4 Packed) : ‖scalarH u‖ ≤ ‖u‖ :=
  disassemble_norm_le u (.inr ())

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ y₁ : X} {r K G t : ℝ}
    {q p : H4 Z}

namespace Data

variable (h : Data a b y₀ r)

include h
theorem vector (he : r < ‖y₁-y₀‖) : VectorParam (slice a b) univ y₀ y₁ r := by
  refine ⟨isOpen_univ,(pack.contDiff.comp (h.smooth_a.prodMk h.smooth_b)).contDiffOn,
    ?_,h.pos,he⟩
  intro t _ y hy z
  exact congrArg pack (Prod.ext (h.exterior t y z t y₁ z hy he rfl).1
    (h.exterior t y z t y₁ z hy he rfl).2)

theorem value_apply (he : r < ‖y₁-y₀‖) (t : ℝ) (q : H4 Z) (x : X) :
    rep ((h.vector he).value (t,q)) x = slice a b t (x,rep q x) := by
  rw [(h.vector he).value_apply (mem_univ t)]
  have he' : slice a b t (y₁,0) = 0 := by
    obtain ⟨ha,hb⟩ := h.zero t y₁ 0 he rfl
    rw [slice,ha,hb]
    exact map_zero pack
  exact (congrArg (slice a b t (x,rep q x) - ·) he').trans (sub_zero _)

theorem coefficient_le (ht : t ∈ Icc (0:ℝ) 1)
    (hG : 0 ≤ G) (hΓ : Γ a b (ρ K) ≤ ENNReal.ofReal G) :
    arrayConstant Five * (Composition.Γ (slice a b t) 5 (ρ K)).toReal *
      (1+r) * (1+R K)^4 ≤ Λ (arrayConstant Five) K r G := by
  have hc := one_pos.trans_le (arrayConstant_one Five)
  have hr := h.pos
  unfold Λ
  gcongr arrayConstant Five * ?_ * (1+r) * (1+R K)^4
  exact (ENNReal.toReal_le_of_le_ofReal hG ((h.slice_le ht _).trans hΓ))

theorem estimate (he : r < ‖y₁-y₀‖) (ht : t ∈ Icc (0:ℝ) 1)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (hΓ : Γ a b (ρ K) ≤ ENNReal.ofReal G)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ K) (hqR : ‖q‖ ≤ R K) :
    ‖(h.vector he).value (t,q)‖ ≤ Λ (arrayConstant Five) K r G := by
  have hr : 0 < R K := add_pos_of_nonneg_of_pos hK one_pos
  exact ((h.vector he).estimate (mem_univ t) (mul_pos CS_pos hr) hr hqρ hqR).trans
    (h.coefficient_le ht hG hΓ)

theorem difference (he : r < ‖y₁-y₀‖) (ht : t ∈ Icc (0:ℝ) 1)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (hΓ : Γ a b (ρ K) ≤ ENNReal.ofReal G)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ K) (hqR : ‖q‖ ≤ R K)
    (hpρ : ∀ x, ‖rep p x‖ ≤ ρ K) (hpR : ‖p‖ ≤ R K) :
    ‖(h.vector he).value (t,q) - (h.vector he).value (t,p)‖ ≤
      Λ (arrayConstant Five) K r G * ‖q-p‖ := by
  have hr : 0 < R K := add_pos_of_nonneg_of_pos hK one_pos
  exact ((h.vector he).difference (mem_univ t) (mul_pos CS_pos hr) hr hqρ hqR hpρ hpR).trans
    (mul_le_mul_of_nonneg_right (h.coefficient_le ht hG hΓ) (norm_nonneg _))

end Data
end Curvature.Parabolic.Coefficients
