import Curvature.Optical.AngularGeometry.SlabRules
import Curvature.Optical.PhaseSlab.Coefficients

/-!
# Metric compatibility on a normal slab

The spacetime connection of a normal slab is compatible with the metric up to the included
endpoints, for vector fields which are smooth there. In a product chart this is the compatibility
of the local connection, and the derivative at an endpoint is one sided.
-/

open Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Chart (Lin)
open ClosedData (coords)
open Slab (side coord)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : NormalSlab J E M) {Y Z : ℝ × M → ℝ × E} {p : ℝ × M}

/-- The rule `X(g(Y,Z)) = g(𝐃_X Y,Z) + g(Y,𝐃_X Z)` on the slab. -/
theorem metric_rule (hY : SmoothVector J Y) (hZ : SmoothVector J Z) (hp : p.1 ∈ J.carrier)
    (X : ℝ × E) : diff J (fun q => D.metric q (Y q) (Z q)) p X =
      D.metric p (D.cov p Y X) (Z p) + D.metric p (Y p) (D.cov p Z X) := by
  let χ := preferred (E := E) p
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hx : p.2 ∈ χ.source := preferred_source p
  let Q := D.chart hχ (isOpen_univ (X := ℝ))
  have hq : (coords χ p,(0:ℝ)) ∈ Q.R := ⟨point_region hp,mem_univ _⟩
  have h := LocalMetric.compatible (P := Q) (Y := fun q => rep χ Y q.1)
    (Z := fun q => rep χ Z q.1) (.lift (hY χ hχ)) (.lift (hZ χ hχ)) hq X
  have hv (W : ℝ × M → ℝ × E) : rep χ W (coords χ p) = W p :=
    (rep_coords hx W).trans (frame_preferred p _)
  have hg (v w : ℝ × E) : D.metricIn χ (coords χ p) v w = D.metric p v w := by
    have h := D.metricIn_frame hχ hx v w
    simp only [χ,frame_preferred] at h
    exact h
  have he : EqOn (fun z => D.metricIn χ z (rep χ Y z) (rep χ Z z))
      (coord χ (fun q => D.metric q (Y q) (Z q))) (region J χ) := fun z hz => by
    obtain ⟨q,-,hy,rfl⟩ := region_point hz
    simp only [rep_coords hy,D.metricIn_frame hχ hy,coord_apply hy]
  have hd : Q.D (fun q => D.metricIn χ q.1 (rep χ Y q.1) (rep χ Z q.1)) (coords χ p,(0:ℝ)) X =
      diff J (fun q => D.metric q (Y q) (Z q)) p X :=
    congrArg (fun L : Lin (ℝ × E) ℝ => L X)
      ((region_near he (point_region hp)).fderivWithin_eq (he (point_region hp)))
  change Q.D (fun q => D.metricIn χ q.1 (rep χ Y q.1) (rep χ Z q.1)) (coords χ p,(0:ℝ)) X =
    D.metricIn χ (coords χ p) (Q.cov (fun q => rep χ Y q.1) (coords χ p,(0:ℝ)) X)
      (rep χ Z (coords χ p)) + D.metricIn χ (coords χ p) (rep χ Y (coords χ p))
        (Q.cov (fun q => rep χ Z q.1) (coords χ p,(0:ℝ)) X) at h
  rw [hd,hv,hv,hg,hg] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The differential of a function which is constant on the slab vanishes there. -/
theorem diff_constant {f : ℝ × M → ℝ} {a : ℝ} (hf : ∀ q : ℝ × M, q.1 ∈ J.carrier → f q = a)
    (hp : p.1 ∈ J.carrier) : diff (E := E) J f p = 0 := by
  have h : EqOn (coord (chartAt E p.2) f) (fun _ => a) (side J.carrier E) := fun z hz =>
    hf (z.1,(chartAt E p.2).symm z.2) hz.1
  rw [diff,fderivWithin_congr h (h ⟨hp,mem_univ _⟩)]
  exact fderivWithin_const_apply _

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Functions which are opposite on a slice have opposite slice gradients there. -/
theorem grad_neg {f g : ℝ × M → ℝ} (h : ∀ x, f (p.1,x) = -g (p.1,x)) :
    D.grad p f = -D.grad p g := by
  have h1 : mvfderiv 𝓘(ℝ,E) (fun x => f (p.1,x)) p.2 =
      -mvfderiv 𝓘(ℝ,E) (fun x => g (p.1,x)) p.2 := by
    rw [funext h]
    exact mfderiv_neg (I := 𝓘(ℝ,E)) (f := fun x => g (p.1,x)) (x := p.2)
  rw [NormalSlab.grad,NormalSlab.grad,gradient,gradient,h1,map_neg]
  rfl

end Curvature.Optical.AngularGeometry.NormalSlab
