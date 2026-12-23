import Curvature.Optical.HessianProjection.AngleDerivatives

/-!
# The derivatives of the function s and of the field U

The product rules of the slab connection for a smooth function times a smooth spatial field. With
the metric rule they give `Y(s) = γ(∇_YN,N') + γ(N,∇_YN')` and
`∇_YU = ∇_YN - Y(s)N' - s∇_YN'`, for `st:PIV-B2:Us-lemma` and `st:PIV-B2:acceleration-lemma`.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A}

section Rules

variable {a : ℝ × M → ℝ} {Y Z : ℝ × M → ℝ × E} {p : ℝ × M}

omit [FiniteDimensional ℝ E] in
theorem smooth_smul (ha : SmoothFunction J E a) (hY : SmoothVector J Y) :
    SmoothVector J fun q => a q • Y q := fun χ hχ =>
  ((ha χ hχ).smul (hY χ hχ)).congr fun _ _ => map_smul _ _ _

omit [FiniteDimensional ℝ E] in
theorem smooth_sub (hY : SmoothVector J Y) (hZ : SmoothVector J Z) :
    SmoothVector J fun q => Y q - Z q := fun χ hχ =>
  ((hY χ hχ).sub (hZ χ hχ)).congr fun _ _ => map_sub _ _ _

variable [IsManifold 𝓘(ℝ,E) ∞ M] (hp : p.1 ∈ J.carrier)
include hp

/-- `𝐃_X(aY) = X(a)Y + a𝐃_XY` for smooth fields on the slab. -/
theorem cov_smul (D : NormalSlab J E M) (ha : SmoothFunction J E a) (hY : SmoothVector J Y)
    (X : ℝ × E) : D.cov p (fun q => a q • Y q) X = diff J a p X • Y p + a p • D.cov p Y X := by
  let χ := preferred (E := E) p
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hx : p.2 ∈ χ.source := preferred_source p
  let Q := D.chart hχ (isOpen_univ (X := ℝ))
  have hq : (coords χ p,(0:ℝ)) ∈ Q.R := ⟨point_region hp,mem_univ _⟩
  have h := LocalMetric.cov_smul (P := Q) (a := fun q => coord χ a q.1)
    (Y := fun q => rep χ Y q.1) (.lift (ha χ hχ)) (.lift (hY χ hχ)) hq X
  have hv : rep χ Y (coords χ p) = Y p := (rep_coords hx Y).trans (frame_preferred p _)
  have hr : rep χ (fun q => a q • Y q) = fun z => coord χ a z • rep χ Y z :=
    funext fun _ => map_smul _ _ _
  have hc : coord χ a (coords χ p) = a p := coord_apply hx a
  change D.covIn χ (rep χ fun q => a q • Y q) (coords χ p) X = _
  rw [hr]
  refine h.trans ?_
  change Q.D (fun q => coord χ a q.1) (coords χ p,(0:ℝ)) X • rep χ Y (coords χ p) +
    coord χ a (coords χ p) • D.cov p Y X = _
  rw [hv,hc]
  rfl

/-- The rule for spatial fields and the slice connection. -/
theorem covE_smul {y : ℝ × M → E} (ha : SmoothFunction J E a)
    (hy : SmoothVector J fun q => ((0:ℝ),y q)) (X : ℝ × E) :
    covE D p (fun q => a q • y q) X = diff J a p X • y p + a p • covE D p y X := by
  have h := congrArg Prod.snd (cov_smul hp D ha hy X)
  have he : (fun q => a q • ((0:ℝ),y q)) = fun q => ((0:ℝ),a q • y q) :=
    funext fun _ => Prod.ext (smul_zero _) rfl
  rw [he] at h
  exact h

theorem covE_sub {y z : ℝ × M → E} (hy : SmoothVector J fun q => ((0:ℝ),y q))
    (hz : SmoothVector J fun q => ((0:ℝ),z q)) (X : ℝ × E) :
    covE D p (fun q => y q - z q) X = covE D p y X - covE D p z X := by
  have h := congrArg Prod.snd (cov_combination hp D hy hz 1 (-1) X)
  have he : (fun q => (1:ℝ) • ((0:ℝ),y q) + (-1:ℝ) • ((0:ℝ),z q)) =
      fun q => ((0:ℝ),y q - z q) := funext fun _ => Prod.ext (by simp) (by
    change (1:ℝ) • y _ + (-1:ℝ) • z _ = _
    module)
  rw [he] at h
  refine h.trans ?_
  change (1:ℝ) • covE D p y X + (-1:ℝ) • covE D p z X = _
  module

end Rules

variable (P : PositivePhase D G O) {p : ℝ × M} {θ θ' : A}
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (hθ' : θ' ∈ O)
include hθ hθ'

theorem smooth_s : SmoothFunction J E fun q => s P q θ θ' := by
  have h := smooth_pairing (D := D) (smooth_normal P hθ) (smooth_normal P hθ')
  have he : (fun q => D.metric q ((0:ℝ),PhaseSlab.normal P q θ)
      ((0:ℝ),PhaseSlab.normal P q θ')) = fun q => s P q θ θ' :=
    funext fun q => metric_spatial _ _
  rwa [he] at h

theorem smooth_U : SmoothVector J fun q => ((0:ℝ),U P q θ θ') := by
  have h := smooth_sub (smooth_normal P hθ)
    (smooth_smul (smooth_s P hθ hθ') (smooth_normal P hθ'))
  have he : (fun q => ((0:ℝ),PhaseSlab.normal P q θ) -
      s P q θ θ' • ((0:ℝ),PhaseSlab.normal P q θ')) = fun q => ((0:ℝ),U P q θ θ') :=
    funext fun q => Prod.ext (by simp) rfl
  rwa [he] at h

include hp

/-- `Y(s) = γ(∇_YN,N') + γ(N,∇_YN')`. -/
theorem s_derivative (Y : E) : diff J (fun q => s P q θ θ') p ((0:ℝ),Y) =
    D.slice p (nablaN P p θ Y) (PhaseSlab.normal P p θ') +
      D.slice p (PhaseSlab.normal P p θ) (nablaN P p θ' Y) := by
  have h := metric_rule D (smooth_normal P hθ) (smooth_normal P hθ') hp ((0:ℝ),Y)
  have he : (fun q => D.metric q ((0:ℝ),PhaseSlab.normal P q θ)
      ((0:ℝ),PhaseSlab.normal P q θ')) = fun q => s P q θ θ' :=
    funext fun q => metric_spatial _ _
  rw [he] at h
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [PhaseSlab.metric_slice,mul_zero,zero_add]
    rfl
  · rw [PhaseSlab.metric_slice,mul_zero,zero_mul,zero_add]
    rfl

/-- `∇_YU = ∇_YN - Y(s)N' - s∇_YN'`. -/
theorem U_derivative (Y : E) : covE D p (fun q => U P q θ θ') ((0:ℝ),Y) =
    nablaN P p θ Y - (diff J (fun q => s P q θ θ') p ((0:ℝ),Y) • PhaseSlab.normal P p θ' +
      s P p θ θ' • nablaN P p θ' Y) := by
  have hs := smooth_smul (smooth_s P hθ hθ') (smooth_normal P hθ')
  have he : (fun q => s P q θ θ' • ((0:ℝ),PhaseSlab.normal P q θ')) =
      fun q => ((0:ℝ),s P q θ θ' • PhaseSlab.normal P q θ') :=
    funext fun _ => Prod.ext (smul_zero _) rfl
  rw [he] at hs
  refine (covE_sub hp (smooth_normal P hθ) hs _).trans ?_
  rw [covE_smul hp (smooth_s P hθ hθ') (smooth_normal P hθ')]
  rfl

end Curvature.Optical.Canonical
