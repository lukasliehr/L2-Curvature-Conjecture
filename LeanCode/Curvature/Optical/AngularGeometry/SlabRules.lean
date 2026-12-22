import Curvature.Optical.AngularGeometry.Derived

/-!
# Evaluation rules on the slab

The two displayed rules of `st:fm114-1:geometry` for a covariant screen tensor and screen vector
fields at a fixed angle. Both are the tensor rule for the spacetime connection. A screen tensor does
not see the components of its arguments normal to the screen. The derivative of another extension
differs through these components alone.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open Function (update)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} {Y : Fin r → ℝ × M → ℝ × E} {p : ℝ × M}

namespace NormalSlab

variable (D : NormalSlab J E M)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem point_region (hp : p.1 ∈ J.carrier) :
    coords (preferred (E := E) p) p ∈ region J (preferred (E := E) p) :=
  mem_region.mpr ⟨hp,(preferred p).map_source (preferred_source p)⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The covariant derivative depends on the values on the slab alone. -/
theorem covT_congr (h : ∀ q : ℝ × M, q.1 ∈ J.carrier → T q = T' q) (hp : p.1 ∈ J.carrier) :
    D.covT p T = D.covT p T' :=
  covTIn_congr D (fun z hz => congrArg (pull (frame (preferred p) _).inverse)
    (h (z.1,(preferred p).symm z.2) hz.1.1)) (point_region hp)

/-- The rule `X(T(Y)) = (D_X T)(Y) + ∑ T(…,D_X Y_i,…)` on the slab. -/
theorem eval_rule (hT : SmoothTensor J T) (hY : ∀ i, SmoothVector J (Y i))
    (hp : p.1 ∈ J.carrier) (X : ℝ × E) :
    diff J (fun q => T q (fun i => Y i q)) p X = D.covT p T X (fun i => Y i p) +
      ∑ i, T p (update (fun i => Y i p) i (D.cov p (Y i) X)) := by
  let χ := preferred (E := E) p
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hx : p.2 ∈ χ.source := preferred_source p
  let Q := D.chart hχ (isOpen_univ (X := ℝ))
  have hq : (coords χ p,(0:ℝ)) ∈ Q.R := ⟨point_region hp,mem_univ _⟩
  have h := LocalMetric.eval_rule (P := Q) (F := fun q => repT χ T q.1)
    (Y := fun i q => rep χ (Y i) q.1) (.lift (hT χ hχ)) (fun i => .lift (hY i χ hχ)) hq X
  have hv (i : Fin r) : rep χ (Y i) (coords χ p) = Y i p :=
    (rep_coords hx (Y i)).trans (frame_preferred p _)
  have hF : repT χ T (coords χ p) = T p := by
    refine ContinuousMultilinearMap.ext fun m => ?_
    have h := repT_apply hχ hx T m
    simp only [χ,frame_preferred] at h
    exact h
  have he : EqOn (fun z => repT χ T z (fun i => rep χ (Y i) z))
      (coord χ (fun q => T q (fun i => Y i q))) (region J χ) := fun z hz => by
    obtain ⟨q,-,hy,rfl⟩ := region_point hz
    simp only [rep_coords hy,repT_apply hχ hy,coord_apply hy]
  have hd : Q.D (fun q => repT χ T q.1 (fun i => rep χ (Y i) q.1)) (coords χ p,(0:ℝ)) X =
      diff J (fun q => T q (fun i => Y i q)) p X :=
    congrArg (fun L : Lin (ℝ × E) ℝ => L X)
      ((region_near he (point_region hp)).fderivWithin_eq (he (point_region hp)))
  rw [hd] at h
  simp only [hv,hF] at h
  exact h

end NormalSlab

namespace PositivePhase

open NormalSlab

variable {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A}
    (P : PositivePhase D G O) {θ : A}

/-- A smooth covariant screen tensor at the angle `θ`, written in its projected extension. -/
structure ScreenTensor (θ : A) (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) : Prop where
  smooth : SmoothTensor J F
  screen : ∀ p : ℝ × M, p.1 ∈ J.carrier → pull (P.proj p θ) (F p) = F p

/-- A smooth screen vector field at the angle `θ`. -/
structure ScreenVector (θ : A) (Y : ℝ × M → ℝ × E) : Prop where
  smooth : SmoothVector J Y
  screen : ∀ p : ℝ × M, p.1 ∈ J.carrier → P.proj p θ (Y p) = Y p

variable {P} {F F' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
private theorem insert_proj (hp : p.1 ∈ J.carrier) (hY : ∀ i, P.ScreenVector θ (Y i))
    (i : Fin r) (Z : ℝ × E) (j : Fin r) : P.proj p θ (update (fun i => Y i p) i Z j) =
      update (fun i => Y i p) i (P.proj p θ Z) j := by
  by_cases hj : j = i
  · subst hj
    simp
  · simp only [ne_eq,hj,not_false_eq_true,Function.update_of_ne]
    exact (hY j).screen p hp

/-- `(D^P_X F)(Y) = X(F(Y)) - ∑ F(…,D^P_X Y_i,…)` on screen fields. -/
theorem DP_eval (hF : P.ScreenTensor θ F) (hY : ∀ i, P.ScreenVector θ (Y i))
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    P.DP θ F p X (fun i => Y i p) = diff J (fun q => F q (fun i => Y i q)) p X -
      ∑ i, F p (update (fun i => Y i p) i (P.DV θ (Y i) p X)) := by
  have h := D.eval_rule hF.smooth (fun i => (hY i).smooth) hp X
  have h₁ : P.DP θ F p X (fun i => Y i p) = D.covT p F X (fun i => Y i p) := by
    rw [DP,pull_apply,D.covT_congr hF.screen hp]
    exact congrArg _ (funext fun i => (hY i).screen p hp)
  have h₂ (i : Fin r) : F p (update (fun i => Y i p) i (P.DV θ (Y i) p X)) =
      F p (update (fun i => Y i p) i (D.cov p (Y i) X)) := by
    rw [← hF.screen p hp,pull_apply,pull_apply]
    refine congrArg (F p) (funext fun j => ?_)
    rw [insert_proj hp hY,insert_proj hp hY]
    exact congrArg (fun Z => update (fun i => Y i p) i Z j) ((P.laws hp hθ).proj_proj _)
  rw [h₁,h]
  simp only [h₂]
  ring

/-- Two smooth extensions of a screen tensor have derivatives which differ on screen fields by
`-∑ A(…,(1-Π)D_X Y_i,…)`, where `A` is the difference of the extensions. -/
theorem DP_extension (hF : P.ScreenTensor θ F) (hF' : SmoothTensor J F')
    (he : ∀ p : ℝ × M, p.1 ∈ J.carrier → pull (P.proj p θ) (F' p) = F p)
    (hY : ∀ i, P.ScreenVector θ (Y i)) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    (D.covT p F' X - D.covT p F X) (fun i => Y i p) = -∑ i, (F' p - F p)
      (update (fun i => Y i p) i (D.cov p (Y i) X - P.DV θ (Y i) p X)) := by
  have h := D.eval_rule hF.smooth (fun i => (hY i).smooth) hp X
  have h' := D.eval_rule hF' (fun i => (hY i).smooth) hp X
  have hv (q : ℝ × M) (hq : q.1 ∈ J.carrier) :
      F' q (fun i => Y i q) = F q (fun i => Y i q) := by
    rw [← he q hq,pull_apply]
    exact congrArg (F' q) (funext fun i => ((hY i).screen q hq).symm)
  have hd : (diff J (fun q => F' q (fun i => Y i q)) p : Lin (ℝ × E) ℝ) =
      diff J (fun q => F q (fun i => Y i q)) p := by
    have hr : EqOn (coord (preferred (E := E) p) fun q => F' q (fun i => Y i q))
        (coord (preferred (E := E) p) fun q => F q (fun i => Y i q))
        (region J (preferred (E := E) p)) := fun z hz => hv _ hz.1.1
    exact (region_near hr (point_region (E := E) hp)).fderivWithin_eq
      (hr (point_region (E := E) hp))
  have hz (i : Fin r) : (F' p - F p) (update (fun i => Y i p) i (P.DV θ (Y i) p X)) = 0 := by
    rw [sub_apply,sub_eq_zero,← he p hp,pull_apply]
    refine congrArg (F' p) (funext fun j => ?_)
    rw [insert_proj hp hY]
    exact congrArg (fun Z => update (fun i => Y i p) i Z j) ((P.laws hp hθ).proj_proj _).symm
  simp only [ContinuousMultilinearMap.map_update_sub,hz,sub_zero]
  rw [hd,h] at h'
  simp only [sub_apply,Finset.sum_sub_distrib]
  linarith

end PositivePhase
end Curvature.Optical.AngularGeometry
