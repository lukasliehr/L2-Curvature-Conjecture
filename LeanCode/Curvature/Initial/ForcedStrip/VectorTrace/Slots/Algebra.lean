import Curvature.Initial.ForcedStrip.VectorTrace.Regular
import Curvature.Initial.ForcedStrip.Levels.Normal

/-!
# Components and frame contractions in the vector estimate

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). All
identities use within derivatives of the arrays on the original
closed strip. In particular symmetry differentiates through both
caps without requiring a symmetric continuation outside the strip.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form form_symm field Mat)
open Continuity (frame times box)
open Sobolev (axis)

set_option maxHeartbeats 450000

open Matrix

private theorem root_gram {G : Mat 2} (hG : G.PosDef) (i j : Fin 2) :
    (∑ a, euclideanOperator (Phase.orthogonalizer G) (axis a) i *
      euclideanOperator (Phase.orthogonalizer G) (axis a) j) = G⁻¹ i j := by
  let R := Phase.orthogonalizer G
  have he (a i : Fin 2) : euclideanOperator R (axis a) i = R i a := by
    change (R *ᵥ (axis a).ofLp) i = _
    simp [Matrix.mulVec,dotProduct,axis]
  obtain ⟨hp,hh⟩ := Phase.orthogonalizer_spec hG
  have hs := Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
  have h : R * Rᵀ = G⁻¹ := by unfold R; rw [hs.eq,← sq,hh]
  unfold R at he
  simp only [he]
  exact congrArg (fun A : Mat 2 => A i j) h

theorem plane_trace {G : Mat 2} (hG : G.PosDef) (A : Chart.Form Plane) :
    (∑ a, A (euclideanOperator (Phase.orthogonalizer G) (axis a))
       (euclideanOperator (Phase.orthogonalizer G) (axis a))) =
      ∑ i, ∑ j, G⁻¹ i j * A (axis i) (axis j) := by
  have he (u v : Plane) :
      A u v = ∑ i, ∑ j, u i * (v j * A (axis i) (axis j)) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis u,← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  conv_lhs => arg 2; ext a; rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← mul_assoc,← Finset.sum_mul,root_gram hG]

variable {P : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} {s : ℝ} {T : Ambient → AmbientTensor 0 2}

variable (H : Datum P CL ε g k F) (hT : Regular (F.S w) T)
    (hsym : ∀ x ∈ F.S w, ∀ v z, covTwo (T x) v z = covTwo (T x) z v)
    (hx : x ∈ F.S w)

include hT hx

theorem tensor_partial_symm (hs : ∀ x ∈ F.S w, ∀ v z, covTwo (T x) v z = covTwo (T x) z v)
    (Y v z : Ambient) :
    covTwo (fderivWithin ℝ T (F.S w) x Y) v z =
      covTwo (fderivWithin ℝ T (F.S w) x Y) z v := by
  let L (a b : Ambient) := (ContinuousLinearMap.apply ℝ ℝ b).comp
    ((ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) a).comp covTwoL)
  have he : EqOn (L v z ∘ T) (L z v ∘ T) (F.S w) := fun _ hy => hs _ hy v z
  have hd := (hT.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have ht (a b) := ((L a b).hasFDerivAt.comp_hasFDerivWithinAt x hd).fderivWithin
    (F.unique w x hx)
  have hh := fderivWithin_congr (𝕜 := ℝ) he (he hx)
  rw [ht,ht] at hh
  exact DFunLike.congr_fun hh Y

include H

theorem normalForm_deriv (Y Z : Ambient) :
    covOne (fderivWithin ℝ (normalForm F g w T) (F.S w) x Y) Z =
      covTwo (T x) (fderivWithin ℝ (F.N g w) (F.S w) x Y) Z +
        covTwo (fderivWithin ℝ T (F.S w) x Y) (F.N g w x) Z := by
  have he : covOneL ∘ normalForm F g w T =
      (fun y => (covTwoL ∘ T) y (F.N g w y)) := by
    funext y
    ext1 v
    exact normalForm_apply F g w T y v
  have hn := (((H.inverse.joint_N H.ambient).restrict w).smooth.differentiableOn
    (by simp) _ hx).hasFDerivWithinAt
  have ht := covTwoL.hasFDerivAt.comp_hasFDerivWithinAt x
    (hT.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hu := (regular_normalForm H hT).smooth.differentiableOn (by simp) _ hx
  have hh := (covOneL.hasFDerivAt.comp_hasFDerivWithinAt x hu.hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)
  rw [he,(ht.clm_apply hn).fderivWithin (F.unique w x hx)] at hh
  exact DFunLike.congr_fun (DFunLike.congr_fun hh.symm Y) Z

omit hx hT in
theorem metricTrace_frame (A : Ambient → Chart.Form Ambient) (x : Ambient) :
    Chart.metricTrace (field g) A x =
      ∑ i, A x (frame (g x) i) (frame (g x) i) := by
  have hg := (Local.of_radius H.ambient.data).patch.chart
  rw [hg.metricTrace_eq_sum (mem_univ x) (RicciCoordinates.basis 3),
    frame_form (H.ambient.data.positive x)]
  simp only [field,RicciCoordinates.gram_form,RicciCoordinates.basis_apply]
  rfl

theorem trace_deriv (Y : Ambient) :
    fderivWithin ℝ (trace g T) (F.S w) x Y =
      ∑ i, ∑ j, (g x)⁻¹ i j *
        (covTwo (fderivWithin ℝ T (F.S w) x Y) (axis i) (axis j) -
          covTwo (T x) (Chart.christoffel (field g) x Y (axis i)) (axis j) -
          covTwo (T x) (axis i) (Chart.christoffel (field g) x Y (axis j))) := by
  obtain ⟨O,A,ho,hxO,hA,he⟩ := hT x hx
  have ha := (hA.contDiffAt (ho.mem_nhds hxO)).differentiableAt (by simp)
  have hb := covTwoL.differentiableAt.comp x ha
  have hg := (Local.of_radius H.ambient.data).patch.chart
  have hd : DifferentiableAt ℝ (Chart.metricTrace (field g) (covTwoL ∘ A)) x :=
    Chart.traceL.differentiableAt.comp x
      (((hg.smooth_inverse.contDiffAt (univ_mem (f := 𝓝 x))).differentiableAt
        (by simp)).clm_comp hb)
  have hm : EqOn (Chart.metricTrace (field g) (covTwoL ∘ A)) (trace g T)
      (O ∩ F.S w) := by
    intro y hy
    rw [metricTrace_frame H,Function.comp_apply,covTwoL_apply,he hy]
    rfl
  rw [← Levels.derivative_eq ho hxO hx hd hm,hg.metricTrace_deriv (mem_univ x)
    (RicciCoordinates.basis 3) hb]
  have hh := (covTwoL.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  rw [Levels.derivative_eq ho hxO hx ha he] at hh
  simp only [Chart.formD_apply hb,hh,ContinuousLinearMap.comp_apply,Function.comp_apply,
    covTwoL_apply,he ⟨hxO,hx⟩,field,RicciCoordinates.gram_form,RicciCoordinates.basis_apply,
    sub_add_eq_sub_sub]
  rfl

end Curvature.Initial.ForcedStrip.VectorTrace
