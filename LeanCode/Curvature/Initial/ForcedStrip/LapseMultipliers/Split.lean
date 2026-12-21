import Curvature.Initial.ForcedStrip.LapseMultipliers.Arrays
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# Tangential and normal parts of a derivative

For `st:initial-angular:lapse-multipliers`, the full derivative size
uses the metric frame, whereas its tangential part uses the graph
columns. The resolution of the identity gives the exact splitting
without any regularity assumption on the choice of leaf frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame frame_resolution)
open Sobolev (axis)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (h : Datum T CL ε g k F) {x : Ambient}

include h

theorem resolve (hx : x ∈ F.S w) (v : Ambient) :
    (∑ i, form (g x) v (F.leafFrame g w x i) • F.leafFrame g w x i) +
      form (g x) v (F.N g w x) • F.N g w x = v := by
  have hp := h.ambient.data.positive
  obtain ⟨ht,ho,hs⟩ := F.frame_basis w hp h.inverse hx
  obtain ⟨c,hc⟩ := hs _ (F.projected_tangent w hp h.inverse hx v)
  have he (i) : form (g x) v (F.leafFrame g w x i) = c i := by
    have hu := F.projection_adjoint hp w x v (F.leafFrame g w x i)
    rw [F.projection_fixed w hp h.inverse hx _ (ht i),hc] at hu
    fin_cases i <;> simpa [Fin.sum_univ_two,add_apply,smul_apply,ho] using hu.symm
  simp_rw [he]
  rw [← hc,Phase.projection,sub_add_cancel]

theorem split (hx : x ∈ F.S w) (A : Chart.Form Ambient) :
    (∑ i, A (frame (g x) i) (frame (g x) i)) =
    (∑ j, A (F.leafFrame g w x j) (F.leafFrame g w x j)) +
      A (F.N g w x) (F.N g w x) := by
  let e := frame (g x)
  let t := F.leafFrame g w x
  let n := F.N g w x
  have he (v) : (∑ i, form (g x) (e i) v * A (e i) v) = A v v := by
    have hh := congrArg (fun z => A z v) (frame_resolution (h.ambient.data.positive x) v)
    simpa only [e,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul] using hh
  have hh (i) : A (e i) (e i) =
      (∑ j, form (g x) (e i) (t j) * A (e i) (t j)) +
        form (g x) (e i) n * A (e i) n := by
    simpa only [t,n,map_add,map_sum,map_smul,smul_eq_mul] using
      (congrArg (A (e i)) (resolve h hx (e i))).symm
  change (∑ i, A (e i) (e i)) = _
  simp_rw [hh]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp_rw [he]
  rfl

theorem derivative_sq (hx : x ∈ F.S w) (V : Ambient → Ambient) :
    F.vectorDLength g w V x ^ 2 = F.vectorPLength g w V x ^ 2 +
      length (g x) (F.vectorN g w V x) ^ 2 := by
  let D := F.vectorDCLM g w x V
  rw [Phase.vectorDLength,Phase.vectorPLength,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  simp_rw [length_sq (h.ambient.data.positive x)]
  exact split h hx ((form (g x)).bilinearComp D D)

theorem projection_sq (hx : x ∈ F.S w) (v : Ambient) :
    length (g x) (F.projection g w x v) ^ 2 + form (g x) v (F.N g w x)^2 =
      length (g x) v ^ 2 := by
  have hp := h.ambient.data.positive
  simp only [length_sq (hp x),Phase.projection,map_sub,sub_apply,map_smul,smul_apply,
    smul_eq_mul,h.inverse.unit hp w hx,form_symm (h.ambient.data.metric_symm x) (F.N g w x) v]
  ring

theorem projection_le (hx : x ∈ F.S w) (v : Ambient) :
    length (g x) (F.projection g w x v) ≤ length (g x) v :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (projection_sq h hx v))
    (Real.sqrt_nonneg _)

theorem tangential_sq (hx : x ∈ F.S w) (f : Ambient → ℝ) :
    (∑ i, (fderivWithin ℝ f (F.S w) x (F.leafFrame g w x i))^2) =
      length (g x) (F.dP g w f x)^2 := by
  let p := F.dP g w f x
  have hp := h.ambient.data.positive
  have ht (i) : form (g x) p (F.leafFrame g w x i) =
      fderivWithin ℝ f (F.S w) x (F.leafFrame g w x i) := by
    rw [show p = F.projection g w x (F.gradScalar g w f x) from rfl,
      F.projection_adjoint hp,F.projection_fixed w hp h.inverse hx _
        (F.frame_du w g h.inverse hx i),F.scalar_musical hp]
  have hn : form (g x) p (F.N g w x) = 0 :=
    F.projected_unit hp w x _ (h.inverse.unit hp w hx)
  have he := congrArg (form (g x) p) (resolve h hx p)
  simp only [map_add,map_sum,map_smul,smul_eq_mul,ht,hn,zero_mul,add_zero] at he
  simp_rw [sq]
  rw [← sq,length_sq (hp x)]
  exact he

theorem scalar_tangent {f : Ambient → ℝ} (hf : Regular (F.S w) f)
    (hx : x ∈ F.S w) :
    F.tensorPLength g w (scalar ∘ f) x = length (g x) (F.dP g w f x) := by
  simp only [Phase.tensorPLength,scalar_deriv hf hx,scalar_length,sq_abs,tangential_sq h hx,
    Real.sqrt_sq (show 0 ≤ length _ _ from Real.sqrt_nonneg _)]

end Curvature.Initial.ForcedStrip.LapseMultipliers
