import Curvature.Initial.HorizontalDerivatives.Projection
import Curvature.Initial.ForcedStrip.LapseMultipliers.Split

/-!
# Resolving the two tangent slots

Use the orthonormal graph columns and the ambient resolution
of the identity. Orthogonal projection in the output slot can
only decrease the squared length.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.LapseMultipliers (length_sq)
open Continuity (length frame_resolution)
variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)
local notation "φX" => (fun y => F.X w (s,y))
local notation "γ" => F.gamma g w s
local notation "P" => F.push w s
local notation "Γ" => Chart.christoffel (field g)
local notation "Γ₀" => Chart.christoffel (field γ)

include h

theorem resolve (y : Plane) (v : Ambient) :
    (∑ i, form (g (φX y)) v (F.leafFrame g w (φX y) i) • F.leafFrame g w (φX y) i) +
      form (g (φX y)) v (F.N g w (φX y)) • F.N g w (φX y) = v := by
  let x := φX y
  let V := F.projection g w x v
  obtain ⟨z,hz⟩ := F.frame_spans h.metric w h.time y (F.foot w V)
  rw [push_foot h y V (project_tangent h y _)] at hz
  have he (i : Fin 2) : F.projection g w x (F.leafFrame g w x i) = F.leafFrame g w x i := by
    have hu : (s,y) ∈ box 2 := ⟨h.time,trivial⟩
    simp only [x,Phase.leafFrame,F.u_X w hu,F.foot_X,project_push h]
  have hi (i : Fin 2) : form (g x) v (F.leafFrame g w x i) = z i := by
    have hv := F.projection_adjoint h.metric w x v (F.leafFrame g w x i)
    rw [he] at hv
    have ha := F.frame_pair h.metric w (mem F w h.time y).1
    change form (g x) V _ = _ at hv
    rw [hz] at hv
    fin_cases i <;> simpa [x,Fin.sum_univ_two,add_apply,smul_apply,ha] using hv.symm
  change (∑ i, form (g x) v (F.leafFrame g w x i) • F.leafFrame g w x i) +
    form (g x) v (F.N g w x) • F.N g w x = v
  simp_rw [hi]
  rw [← hz]
  exact sub_add_cancel ..

theorem trace_split (y : Plane) (B : Chart.Form Ambient) :
    let x := φX y
    (∑ i, B (frame (g x) i) (frame (g x) i)) =
      (∑ j, B (F.leafFrame g w x j) (F.leafFrame g w x j)) +
        B (F.N g w x) (F.N g w x) := by
  intro x
  let e := frame (g x)
  let t := F.leafFrame g w x
  let n := F.N g w x
  have he (v) : (∑ i, form (g x) (e i) v * B (e i) v) = B v v := by
    have hh := congrArg (fun z => B z v) (frame_resolution (h.metric x) v)
    simpa only [e,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul] using hh
  have hh (i) : B (e i) (e i) =
      (∑ j, form (g x) (e i) (t j) * B (e i) (t j)) +
        form (g x) (e i) n * B (e i) n := by
    simpa only [t,n,map_add,map_sum,map_smul,smul_eq_mul] using
      (congrArg (B (e i)) (resolve h y (e i))).symm
  change (∑ i, B (e i) (e i)) = _
  simp_rw [hh]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp_rw [he]
  rfl

theorem projection_square (y : Plane) (v : Ambient) :
    length (g (φX y)) (F.projection g w (φX y) v)^2 ≤ length (g (φX y)) v ^ 2 := by
  let x := φX y
  have he : length (g x) (F.projection g w x v)^2 + form (g x) v (F.N g w x)^2 =
      length (g x) v ^ 2 := by
    simp only [x,length_sq (h.metric _),Phase.projection,map_sub,sub_apply,map_smul,smul_apply,
      smul_eq_mul,normal_unit h,RicciCoordinates.form_symm
        (Matrix.isHermitian_iff_isSymm.mp (h.metric _).isHermitian) (F.N g w (φX y)) v]
    ring
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he

theorem derivative_trace (y : Plane) (V : Ambient → Ambient) :
    let x := φX y
    (∑ i, length (g x) (F.vectorD g w V x (F.projection g w x (frame (g x) i)))^2) =
      F.vectorPLength g w V x ^ 2 := by
  intro x
  let L := (F.vectorDCLM g w x V).comp (F.projectionCLM g w x)
  have he (i : Fin 2) : L (F.leafFrame g w x i) = F.vectorD g w V x (F.leafFrame g w x i) := by
    have hu : (s,y) ∈ box 2 := ⟨h.time,trivial⟩
    simp only [L,ContinuousLinearMap.comp_apply,Phase.projectionCLM_apply,Phase.vectorDCLM_apply,
      x,Phase.leafFrame,F.u_X w hu,F.foot_X,project_push h]
  have hz : L (F.N g w x) = 0 := by
    rw [show L (F.N g w x) = F.vectorDCLM g w x V (F.projection g w x (F.N g w x)) from rfl,
      Phase.projection,normal_unit h,one_smul,sub_self,map_zero]
  have ht := trace_split h y ((form (g x)).bilinearComp L L)
  rw [Phase.vectorPLength,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [length_sq (h.metric x)]
  dsimp only [x] at he hz
  simp only [ContinuousLinearMap.bilinearComp_apply,he,hz,map_zero,add_zero] at ht
  exact ht

end Curvature.Initial.HorizontalDerivatives
