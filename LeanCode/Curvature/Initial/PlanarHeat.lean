import Curvature.Initial.PlanarHeat.Path

/-!
# Real and complex forward heat estimates on the fixed graph plane

Lemma `st:strip:planar-heat`. It suffices to take the prescribed C¹
path at any one integer order above b+2. The same constant 12 works
for the whole time range and both scalar fields, for all real b.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.PlanarHeat
open Parabolic
open Sobolev (Hs)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

variable {b r : ℝ} {m : ℕ}

theorem estimate_c1 {𝕜 V X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    [NormedSpace ℝ Z]
    {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {A : Z →L[𝕜] X}
    (M : HeatInverse.Model i j (-A)) (B : V →L[ℝ] X) (L : V →L[ℝ] Z)
    (he : ∀ x, i (j (L x)) = B x)
    (hr : -2 < r) (ht : r ≤ 2) (p : ℝ → V) (hp : ContDiffOn ℝ 1 p (I r)) (h₀ : p (-2) = 0) :
    energy r j (L ∘ p) (B ∘ derivWithin p (I r)) ≤
      12 * l2 r (fun t => B (derivWithin p (I r) t) - A (L (p t))) := by
  have hh := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hr)).mp hp
  have hd (t) (h : t ∈ I r) : HasDerivWithinAt (i ∘ j ∘ L ∘ p)
      ((B ∘ derivWithin p (I r)) t) (I r) t := by
    rw [show i ∘ j ∘ L ∘ p = B ∘ p from funext fun _ => he _]
    exact B.hasFDerivAt.comp_hasDerivWithinAt t (hh.1 t h).hasDerivWithinAt
  have h := estimate M hr ht (L.continuous.comp_continuousOn hp.continuousOn)
    (B.continuous.comp_continuousOn hh.2) (by simp [h₀]) hd
  simpa only [Function.comp_apply,neg_apply,sub_eq_add_neg] using h

theorem complex (hr : -2 < r) (ht : r ≤ 2) (hm : b+2 ≤ m)
    (p : ℝ → Hs (m:ℝ) 2 ℂ) (hp : ContDiffOn ℝ 1 p (I r)) (h₀ : p (-2) = 0) :
    let u := Hs.lower hm ∘ p
    let v := Hs.lower (by linarith : b ≤ m) ∘ derivWithin p (I r)
    energy r (Hs.lower (by linarith : b+1 ≤ b+2)) u v ≤
      12 * l2 r (fun t => v t - laplace b 2 ℂ (u t)) := by
  exact estimate_c1 (HeatInverse.complexModel b 2)
    ((Hs.lower (d := 2) (E := ℂ) (by linarith : b ≤ m)).restrictScalars ℝ)
    ((Hs.lower (d := 2) (E := ℂ) hm).restrictScalars ℝ)
    (fun x => by
      change Hs.lower (by linarith : b ≤ b+1) (Hs.lower (by linarith : b+1 ≤ b+2) (Hs.lower hm x)) = Hs.lower (by linarith : b ≤ m) x
      rw [Hs.lower_trans,Hs.lower_trans]) hr ht p hp h₀

theorem real (hr : -2 < r) (ht : r ≤ 2) (hm : b+2 ≤ m)
    (p : ℝ → H (m:ℝ)) (hp : ContDiffOn ℝ 1 p (I r)) (h₀ : p (-2) = 0) :
    let u := realLower hm 2 ℝ ∘ p
    let v := realLower (by linarith : b ≤ m) 2 ℝ ∘ derivWithin p (I r)
    energy r (realLower (by linarith : b+1 ≤ b+2) 2 ℝ) u v ≤
      12 * l2 r (fun t => v t - realLaplace b 2 ℝ (u t)) := by
  exact estimate_c1 (HeatInverse.realModel b 2)
    (realLower (by linarith : b ≤ m) 2 ℝ) (realLower hm 2 ℝ)
    (fun x => by rw [realLower_trans,realLower_trans]) hr ht p hp h₀

theorem order (b : ℝ) : ∃ m : ℕ, b+2 ≤ (m:ℝ) := exists_nat_ge _

end Curvature.Initial.PlanarHeat
