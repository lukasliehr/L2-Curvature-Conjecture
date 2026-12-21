import Curvature.Geometry.Temporal.Along
import Curvature.Geometry.Temporal.ProperTime.Integral

/-!
# Changing the parameter in covariant differentiation

The within-derivative of a scalar parameter change multiplies both the
ordinary derivative and the connection term by the same scalar. This
applies at either end of the proper-time interval.

See `st:fd010-1:normal-velocity`.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {A B : Set ℝ} {s : ℝ} {γ : ℝ → M}
    {Y : ∀ r, TangentSpace I (γ r)} {u v : E}
    [FiniteDimensional ℝ E] [IsManifold I 1 M]

theorem alongD_reparametrize (hg : SmoothMetric I g)
    {r : ℝ → ℝ} {c : ℝ} (hd : HasDerivWithinAt r c B s)
    (hu : UniqueDiffWithinAt ℝ B s) (hu' : UniqueDiffWithinAt ℝ A (r s)) (hm : MapsTo r B A)
    (hc : HasDerivWithinAt (extChartAt I (γ (r s)) ∘ γ) u A (r s))
    (hY : HasDerivWithinAt (alongCoords I (γ (r s)) γ Y) v A (r s)) :
    alongD hg (γ ∘ r) (fun z => Y (r z)) B s = c • alongD hg γ Y A (r s) := by
  let p := γ (r s)
  have he : derivWithin (alongCoords I p (γ ∘ r) (fun z => Y (r z))) B s = c • v :=
    (hY.scomp _ hd hm).derivWithin hu
  have he' : derivWithin (extChartAt I p ∘ (γ ∘ r)) B s = c • u :=
    (hc.scomp _ hd hm).derivWithin hu
  unfold alongD
  dsimp only [Function.comp_apply]
  rw [he,he',hc.derivWithin hu',hY.derivWithin hu',map_smul,smul_apply,← smul_add,map_smul]
  rfl

variable {J : Time.Domain} {q : ℝ → ℝ} {a : ℝ}

namespace PositiveRate

/-- Transport the result along the inverse identity so that both
derivatives live at exactly the same spacetime point. -/
def properD (h : PositiveRate J q) (ha : a ∈ J.carrier) (hs : s ∈ J.carrier)
    (hg : SmoothMetric I g) (γ : ℝ → M) (Y : ∀ z, TangentSpace I (γ z)) :
    TangentSpace I (γ s) :=
  Eq.rec (motive := fun r _ => TangentSpace I (γ r))
    (alongD hg (γ ∘ properInverse J q a) (fun r => Y (properInverse J q a r))
      (properTime q a '' J.carrier) (properTime q a s)) (h.inverse_time ha hs)

theorem properD_eq (h : PositiveRate J q) (ha : a ∈ J.carrier) (hs : s ∈ J.carrier)
    (hg : SmoothMetric I g)
    (hc : HasDerivWithinAt (extChartAt I (γ s) ∘ γ) u J.carrier s)
    (hY : HasDerivWithinAt (alongCoords I (γ s) γ Y) v J.carrier s) :
    h.properD ha hs hg γ Y = (q s)⁻¹ • alongD hg γ Y J.carrier s := by
  let r := properInverse J q a
  let z := properTime q a s
  have he : r z = s := h.inverse_time ha hs
  have hz : z ∈ (h.domain ha).carrier := mem_image_of_mem _ hs
  have hu : UniqueDiffWithinAt ℝ J.carrier (r z) := by rw [he]; exact J.uniqueDiff _ hs
  have hm : MapsTo r (properTime q a '' J.carrier) J.carrier := fun _ hy => (Function.invFunOn_pos hy).1
  have hc' : HasDerivWithinAt (extChartAt I (γ (r z)) ∘ γ) u J.carrier (r z) := by rwa [he]
  have hY' : HasDerivWithinAt (alongCoords I (γ (r z)) γ Y) v J.carrier (r z) := by rwa [he]
  have hh := alongD_reparametrize hg (h.inverse_deriv ha hs) ((h.domain ha).uniqueDiff _ hz)
    hu hm hc' hY'
  unfold properD
  rw [hh]
  have transport (t : ℝ) (ht : t = s) :
      Eq.rec (motive := fun r _ => TangentSpace I (γ r))
        ((q s)⁻¹ • alongD hg γ Y J.carrier t) ht =
          (q s)⁻¹ • alongD hg γ Y J.carrier s := by subst t; rfl
  exact transport _ _

end PositiveRate
end Curvature.Temporal
