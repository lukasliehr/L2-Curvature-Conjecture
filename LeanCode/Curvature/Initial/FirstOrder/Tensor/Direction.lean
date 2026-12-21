import Curvature.Initial.FirstOrder.Tensor.Pair

/-!
# Contraction of the covariant derivative against a direction

Lemma 53.14. Apply Cauchy-Schwarz in the new derivative slot and
then sum over every orthonormal component of the old tensor.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open RicciCoordinates (Mat form field)
open Continuity (region box invRoot invRoot_sq invRoot_pos frame frame_pairing frame_resolution)
open Curvature.Tensor (Entries act_apply act_comp covar_apply)
open Sobolev (axis)

variable {m r s : ℕ} {b : ℝ} {g : Field} {f dt : Label → ℝ} {G : Mat 3}
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def covEntry (b : ℝ) (g : Field) (f : Label → ℝ) (T : TField m r s)
    (x : Ambient) (i : Slot m r s) : Ambient →ₗ[ℝ] ℝ where
  toFun v := component (cov b g f T x v) i
  map_add' u v := by
    simp only [component,cov,covar_apply,gamma,ordinary,Matrix.of_apply,map_add,
      _root_.add_apply,PiLp.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [component,cov,covar_apply,gamma,ordinary,Matrix.of_apply,map_smul,
      _root_.smul_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_assoc,← Finset.mul_sum,mul_sub,mul_add]

def framed (b : ℝ) (g : Field) (f : Label → ℝ) (T : TField m r s)
    (x : Ambient) (i : Slot m r s) : Ambient →ₗ[ℝ] ℝ :=
  ∑ I : Word r, ∑ J : Word s,
    ((∏ j, (invRoot (g x))⁻¹ (i.2.1 j) (I j)) *
      ∏ j, invRoot (g x) (J j) (i.2.2 j)) • covEntry b g f T x (i.1,I,J)

theorem framed_apply (T : TField m r s) (x v : Ambient) (i : Slot m r s) :
    framed b g f T x i v = component (ortho (g x) (cov b g f T x v)) i := by
  rw [component,ortho,change,act_apply]
  simp only [framed,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem form_sq (hG : G.PosDef) (v : Ambient) :
    ∑ i, form G (frame G i) v ^ 2 = form G v v := by
  have he := congrArg (fun z => form G z v) (frame_resolution hG v)
  simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,sq] using he

theorem test_sq (hG : G.PosDef) (v : Ambient) (L : Ambient →ₗ[ℝ] ℝ) :
    L v ^ 2 ≤ form G v v * ∑ i, L (frame G i) ^ 2 := by
  have he : L v = ∑ i, form G (frame G i) v * L (frame G i) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg L (frame_resolution hG v)).symm
  rw [he,← form_sq hG]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem directional (h : GraphMeasures.Data b g f dt) (T : TField m r s)
    (x v : Ambient) : length (g x) (cov b g f T x v) ≤ 2 * ‖v‖ * derivSize b g f T x := by
  apply le_of_sq_le_sq _ (by unfold derivSize; positivity)
  rw [mul_pow,length_sq,derivSize_sq]
  simp_rw [length_sq,← framed_apply]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (test_sq (h.definite x) v (framed b g f T x i)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (h.bounds x v).2.trans (by nlinarith [sq_nonneg ‖v‖])

end Curvature.Initial.FirstOrder.Tensor
