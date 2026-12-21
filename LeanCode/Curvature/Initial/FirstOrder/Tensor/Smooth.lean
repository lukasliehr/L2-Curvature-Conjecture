import Curvature.Initial.FirstOrder.Tensor.Pair
import Curvature.Initial.Local.Spatial
import Curvature.Alignment.MatrixRoots.Smooth

/-!
# Continuity of tensor lengths through the end faces

For Lemma 53.14 use the smooth positive inverse root to evaluate the
orthonormal components. Only the squared length is differentiated.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open RicciCoordinates (Mat form field coord coord_regular)
open Continuity (region box invRoot invRoot_sq invRoot_pos frame)
open Curvature.Tensor (Entries act_apply covar_apply)
open Sobolev (axis)

variable {m r s : ℕ} {b : ℝ} {g : Field} {f dt : Label → ℝ} {T : TField m r s}
    (h : GraphMeasures.Data b g f dt)
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
include h

theorem root_smooth : ContDiff ℝ ∞ (fun x => invRoot (g x)) := by
  let G := Parabolic.Graph.Coefficient.project 3 ∘ g
  have he (x : Ambient) : (G x).val = g x :=
    Parabolic.Graph.Coefficient.project_eq (Matrix.isHermitian_iff_isSymm.mp (h.definite x).isHermitian)
  have hc : ContDiff ℝ ∞ G := (Parabolic.Graph.Coefficient.project 3).contDiff.comp h.metric
  have hm : MapsTo G univ (Alignment.MatrixRoots.cone 3) := by
    intro x _
    change (G x).val.PosDef
    rw [he]
    exact h.definite _
  apply contDiffOn_univ.mp
  refine ((Alignment.MatrixRoots.invRoot_smooth 3).comp hc.contDiffOn hm).congr ?_
  intro x hx
  rw [Function.comp_apply,Alignment.MatrixRoots.invRoot_eq (hm hx),he]
  rfl

theorem reverse_smooth : ContDiff ℝ ∞ (fun x => (invRoot (g x))⁻¹) :=
  Parabolic.Graph.inverse_smooth (root_smooth h) (fun x => invRoot_pos (h.definite x))

theorem frame_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x => frame (g x) i) := by
  apply (contDiff_piLp 2).mpr
  intro j
  change ContDiff ℝ ∞ (fun x => ∑ l, invRoot (g x) j l * axis i l)
  exact ContDiff.sum fun l _ =>
    ((coord j l).contDiff.comp (root_smooth h)).mul contDiff_const

theorem square_smooth (hT : ∀ i, ContDiffOn ℝ 1 (entry T i) (region b f)) :
    ContDiffOn ℝ 1 (fun x => size g T x ^ 2) (region b f) := by
  have hh (i : Slot m r s) : ContDiffOn ℝ 1
      (fun x => component (ortho (g x) (values T x)) i) (region b f) := by
    simp only [component,ortho,change,act_apply]
    refine ContDiffOn.sum fun I _ => ContDiffOn.sum fun J _ => ContDiffOn.mul
      (ContDiffOn.mul (contDiffOn_prod fun j _ => ?_) (contDiffOn_prod fun j _ => ?_))
      (hT (i.1,I,J))
    · exact coord_regular ((reverse_smooth h).of_le (by simp)).contDiffOn _ _
    · exact coord_regular ((root_smooth h).of_le (by simp)).contDiffOn _ _
  simp only [size,length_sq]
  exact ContDiffOn.sum fun i _ => (hh i).pow 2

theorem cov_continuous (hT : ∀ i, ContDiffOn ℝ 1 (entry T i) (region b f))
    (a : Fin 3) (i : Slot m r s) :
    ContinuousOn (fun x => component (cov b g f T x (frame (g x) a)) i) (region b f) := by
  have hf := (frame_smooth h a).continuous.continuousOn (s := region b f)
  have hΓ := (Continuity.Rotation.metric h.metric h.definite).smooth_christoffel.continuousOn
  have hc (j k) : ContinuousOn (fun x => gamma g x (frame (g x) a) j k) (region b f) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      (((hΓ.mono (subset_univ _)).clm_apply hf).clm_apply (continuousOn_const (c := axis k)))
  simp only [component,cov,covar_apply,ordinary,Matrix.of_apply]
  refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
  · exact ((hT i).continuousOn_fderivWithin (unique h) le_rfl).clm_apply hf
  · exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
      (hc _ _).mul (hT (i.1,Function.update i.2.1 j k,i.2.2)).continuousOn
  · exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
      (hc _ _).mul (hT (i.1,i.2.1,Function.update i.2.2 j k)).continuousOn

theorem derivative_continuous (hT : ∀ i, ContDiffOn ℝ 1 (entry T i) (region b f)) :
    ContinuousOn (derivSize b g f T) (region b f) := by
  have hh (a) (i : Slot m r s) : ContinuousOn
      (fun x => component (ortho (g x) (cov b g f T x (frame (g x) a))) i)
      (region b f) := by
    simp only [component,ortho,change,act_apply]
    refine continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ =>
      ContinuousOn.mul (ContinuousOn.mul (continuousOn_finsetProd _ fun j _ => ?_)
        (continuousOn_finsetProd _ fun j _ => ?_)) (cov_continuous h hT a (i.1,I,J))
    · exact (coord_regular (reverse_smooth h).contDiffOn _ _).continuousOn
    · exact (coord_regular (root_smooth h).contDiffOn _ _).continuousOn
  unfold derivSize
  simp only [length_sq]
  exact (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun i _ =>
    (hh a i).pow 2).sqrt

end Curvature.Initial.FirstOrder.Tensor
