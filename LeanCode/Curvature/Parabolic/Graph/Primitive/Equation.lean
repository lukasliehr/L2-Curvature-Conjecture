import Curvature.Parabolic.Graph.Primitive.Formula
import Curvature.Parabolic.Graph.Primitive.Integrate
import Curvature.Parabolic.Graph.Primitive.Orders
import Curvature.Parabolic.Graph.Translate

/-!
# Primitive identity for the energy fixed point

In `sc:parabolic:geometric-reduction` add the trace before
identifying the two spatial derivatives of the lift with the
two displacement derivatives of the order-four path. The identity
for the primitive then holds up to and including both faces.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Primitive
open Sobolev (Domain)
open Coefficients (matrixH scalarH lap Q trace5 path5 lift6)
open SmoothGraph (Input arguments)
open SmoothGraph.Spatial (Orbit)
open Energy (μ Times Square)
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 300000
attribute [local instance 2000] HeatInverse.normedZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {T : ℝ} {hT : 0 < T} {U : Input E T} {p : E × Domain 2}

private theorem of_fields (G : Substitution E) (ho : IsOpen Λ) (hu : Orbit Λ U)
    (v : E × Domain 2 → H 6)
    (W : E × Domain 2 → C(Times T,H 5)) (L : E × Domain 2 → Square T (H 6))
    (V F : E × Domain 2 → Square T (H 4))
    (hpath : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Times T,
      realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ (trace5 (v p) + W p t) = U p t)
    (hid : ∀ p, ∀ t : Times T,
      realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ (trace5 (v p) + W p t) =
        realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ (trace5 (v p) + W p (Energy.start hT)) +
          Energy.primitive (V p) t)
    (hcompat : ∀ p, ∀ᵐ s ∂μ T, ∀ hs : s ∈ Icc 0 T, trace5 (L p s) = W p ⟨s,hs⟩)
    (hw : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ᵐ s ∂μ T, V p s - lap (L p s) = F p s)
    (hF : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ᵐ s ∂μ T, ∀ hs : s ∈ Icc 0 T,
      let c := G ((p,s),Q (trace5 (v p) + W p ⟨s,hs⟩))
      F p s = lap (v p) + principal (matrixH c) (v p + L p s) + scalarH c) :
    SmoothGraph.Primitive hT Λ U (formula G) := by
  refine of_ae (V := V) ?_ ?_
  · intro p hp t
    rw [← hpath p hp t,← hpath p hp (Energy.start hT)]
    exact hid p t
  intro p hp
  filter_upwards [hw p hp,hF p hp,hcompat p] with s h₁ h₂ h₃ hs
  have he : trace5 (v p + L p s) = trace5 (v p) + W p ⟨s,hs⟩ := by
    rw [map_add,h₃ hs]
  rw [formula_eq G hu ho hp _ (hpath p hp _) he,sub_eq_iff_eq_add.mp h₁,h₂ hs,map_add lap]
  abel

private theorem equation_lift (w : Energy.realZero hT 4 2) {F : Square T (H 4)}
    (hw : Energy.realEquation w.val F) : ∀ᵐ s ∂μ T,
    Energy.velocity w.val s - lap (lift6 (hT := hT) w s) = F s :=
  ((lap_lift w).and ((Translate.equation_ae w F).mp hw)).mono fun _ h =>
    (congrArg (_ - ·) h.1).trans h.2

theorem of_equation (G : Substitution E) (ho : IsOpen Λ) (hu : Orbit Λ U)
    (v : E × Domain 2 → H 6) (w : E × Domain 2 → Energy.realZero hT 4 2)
    (F : E × Domain 2 → Square T (H 4))
    (hpath : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Times T,
      realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ (trace5 (v p) + path5 (hT := hT) (w p) t) = U p t)
    (hw : ∀ p ∈ Λ ×ˢ ball 0 1, Energy.realEquation (w p).val (F p))
    (hF : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ᵐ s ∂μ T, ∀ hs : s ∈ Icc 0 T,
      let c := G ((p,s),Q (trace5 (v p) + path5 (hT := hT) (w p) ⟨s,hs⟩))
      F p s = lap (v p) + principal (matrixH c) (v p + lift6 (hT := hT) (w p) s) + scalarH c) :
    SmoothGraph.Primitive hT Λ U (formula G) := by
  exact of_fields G ho hu v
    (fun p => path5 (hT := hT) (w p)) (fun p => lift6 (hT := hT) (w p))
    (fun p => Energy.velocity (w p).val) F hpath
    (fun p => path_identity (v p) (w p))
    (fun p => Coefficients.lift6_path5 (hT := hT) (w p))
    (fun p hp => equation_lift (w p) (hw p hp)) hF

end Curvature.Parabolic.Graph.Primitive
