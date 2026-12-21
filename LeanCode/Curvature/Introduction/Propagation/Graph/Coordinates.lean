import Curvature.Registration.EndModel.Translation

/-!
# Model curvature lengths and translations

For `st:fe001-1:graph-observer`, retain all ordered ambient slots.
The count agrees definitionally with the quantity on a wave graph.
Spatial translation in the last formula shifts only the graph base.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X)
open Registration.Scalar (Target)
open Sobolev (axis)
open Einstein (point)

namespace Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem curvatureJet_translate (G : E → Form E) (j : ℕ) (a : E) :
    curvatureJet (fun z => G (z+a)) j = fun y => curvatureJet G j (y+a) := by
  induction j with
  | zero =>
    funext y
    rw [curvatureJet,covJet_zero,curvatureJet,covJet_zero,curvature,curvature,
      curvatureOp_translate]
  | succ j ih =>
    change covDeriv (christoffel (fun z => G (z+a))) (curvatureJet (fun z => G (z+a)) j) =
      fun y => covDeriv (christoffel G) (curvatureJet G j) (y+a)
    rw [ih,christoffel_translate]
    funext y
    rw [covDeriv,covDeriv,fderiv_comp_add_right]

end Chart

namespace Propagation
open Metric

def coordinateSq (G : Target → Chart.Form Target) (j : ℕ) (z : Target) : ℝ :=
  ∑ i : Fin (4+j) → Fin 4, (Chart.curvatureJet G j z (axis ∘ i))^2

theorem coordinateSq_nonneg (G : Target → Chart.Form Target) (j : ℕ) (z : Target) :
    0 ≤ coordinateSq G j z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coordinateSq_continuous {G : Target → Chart.Form Target} {V : Set Target}
    (hG : Chart.IsMetricOn G V) (j : ℕ) : ContinuousOn (coordinateSq G j) V := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (4+j) => Target) ℝ (axis ∘ i)).continuous
    |>.comp_continuousOn (hG.smooth_curvatureJet j).continuousOn).pow 2

theorem coordinateSq_translate (G : Target → Chart.Form Target) (j : ℕ) (a y : Target) :
    coordinateSq (fun z => G (z+a)) j y = coordinateSq G j (y+a) := by
  rw [coordinateSq,coordinateSq,Chart.curvatureJet_translate]

theorem graph_integral_translate (G : Target → Chart.Form Target) (j : ℕ) (q : X)
    (f : X → ℝ) (r : ℝ) :
    (∫⁻ x in ball (0:X) r, ENNReal.ofReal
      (coordinateSq (fun z => G (z+point 0 q)) j (point (f x) x))) =
      ∫⁻ y in ball q r, ENNReal.ofReal (coordinateSq G j (point (f (y-q)) y)) := by
  have he : MeasurableEmbedding (fun x => x+q) :=
    (Homeomorph.addRight q).measurableEmbedding
  have h := (measurePreserving_add_right volume q).restrict_image_emb he (ball (0:X) r)
  have heq : (fun x => x+q) '' ball (0:X) r = ball q r := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [mem_ball,dist_eq_norm] using hy
    · intro hx
      exact ⟨x-q,by simpa [mem_ball,dist_eq_norm] using hx,sub_add_cancel _ _⟩
  rw [← heq,← h.map_eq,he.lintegral_map]
  simp only [coordinateSq_translate,Registration.EndModel.translated_point,add_sub_cancel_right]

end Propagation
end Curvature
