import Curvature.Parabolic.Continuation.GraphEquation.Exterior
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform local Lipschitz estimates for the graph equation

In `st:paracont-b:uniqueness` the slopes are bounded without
any smallness hypothesis. Outside the data disk we may replace
the spatial argument by one fixed exterior point for both jets.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Uniqueness

open Graph (Plane Ambient Field)
open Sobolev (axis)

private def insert : ℝ × Plane × ℝ × Plane →L[ℝ] Graph.Coefficient.Source :=
  LinearMap.toContinuousLinearMap {
    toFun w := pack w.1 w.2.1 w.2.2.1 w.2.2.2
    map_add' u v := by
      refine Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i => ?_))
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [pack]
    map_smul' t v := by
      refine Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i => ?_))
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [pack] }

def pair (g k : Field) (w : ℝ × Plane × ℝ × Plane) :=
  (A g w.1 w.2.1 w.2.2.1 w.2.2.2,lower g k w.1 w.2.1 w.2.2.1 w.2.2.2)

variable {R lo hi : ℝ} {g k : Field} (h : Data R lo hi g k)

theorem matrix_entry (M : RicciCoordinates.Mat 2) (i j : Fin 2) : |M i j| ≤ ‖M‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun b => (M i b)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, (M a b)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem dist_le (s : ℝ) (y : Plane) (u v : ℝ) (p q : Plane) :
    dist (s,y,u,p) (s,y,v,q) ≤ |u-v| + ‖p-q‖ := by
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
  rw [dist_eq_norm p q]
  exact ⟨by positivity,by positivity,le_add_of_nonneg_right (norm_nonneg _),
    le_add_of_nonneg_left (abs_nonneg _)⟩

include h

theorem smooth : ContDiff ℝ ∞ (pair g k) := by
  have he : pair g k = fun w => coefficients g k (insert w) + ((1,0) : RicciCoordinates.Mat 2 × ℝ) := by
    funext w
    obtain ⟨s,y,z,p⟩ := w
    change (A g s y z p,lower g k s y z p) = coefficients g k (pack s y z p) + _
    rw [packed_coefficients]
    simp [A₀]
  rw [he]
  exact ((coefficients_smooth h).comp insert.contDiff).add contDiff_const

theorem reduce (s : ℝ) (y : Plane) :
    ∃ x ∈ closedBall (0:Plane) (R+1), ∀ z p, pair g k (s,y,z,p) = pair g k (s,x,z,p) := by
  rcases le_or_gt ‖y‖ R with hy|hy
  · exact ⟨y,mem_closedBall_zero_iff.mpr (by linarith),fun _ _ => rfl⟩
  let x := (R+1) • axis (0:Fin 2)
  have he : ‖x‖ = R+1 := by
    unfold x
    rw [norm_smul,Real.norm_of_nonneg (by linarith [h.pos] : 0 ≤ R+1)]
    simp [axis]
  refine ⟨x,mem_closedBall_zero_iff.mpr he.le,fun z p => ?_⟩
  have hz := exterior_horizontal h s z p hy
  have hx := exterior_horizontal h s z p (show R < ‖x‖ by linarith)
  exact Prod.ext (hz.1.trans hx.1.symm) (hz.2.trans hx.2.symm)

theorem uniform (a b B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc a b, ∀ y : Plane, ∀ u v : ℝ, ∀ p q : Plane,
      |u| ≤ B → |v| ≤ B → ‖p‖ ≤ B → ‖q‖ ≤ B →
      (∀ i j, |A g s y u p i j| ≤ L) ∧
      (∀ i j, |A g s y u p i j - A g s y v q i j| ≤ L * (|u-v| + ‖p-q‖)) ∧
      |lower g k s y u p - lower g k s y v q| ≤ L * (|u-v| + ‖p-q‖) := by
  let S := Icc a b ×ˢ closedBall (0:Plane) (R+1) ×ˢ
    closedBall (0:ℝ) B ×ˢ closedBall (0:Plane) B
  have hc : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hv : Convex ℝ S := (convex_Icc _ _).prod ((convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _)))
  obtain ⟨L,hL⟩ := (smooth h).contDiffOn.exists_lipschitzOnWith (by simp) hv hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (smooth h).continuous.continuousOn
  refine ⟨max M L,le_max_of_le_right L.coe_nonneg,?_⟩
  intro s hs y u v p q hu hv hp hq
  obtain ⟨x,hx,he⟩ := reduce h s y
  have h₁ : (s,x,u,p) ∈ S := ⟨hs,hx,mem_closedBall_zero_iff.mpr hu,mem_closedBall_zero_iff.mpr hp⟩
  have h₂ : (s,x,v,q) ∈ S := ⟨hs,hx,mem_closedBall_zero_iff.mpr hv,mem_closedBall_zero_iff.mpr hq⟩
  have ha : ‖pair g k (s,y,u,p)‖ ≤ max M L :=
    by rw [he]; exact (hM _ h₁).trans (le_max_left _ _)
  have hd : ‖pair g k (s,y,u,p) - pair g k (s,y,v,q)‖ ≤
      max M L * (|u-v| + ‖p-q‖) := by
    rw [he,he,← dist_eq_norm]
    exact (hL.dist_le_mul _ h₁ _ h₂).trans
      (mul_le_mul (le_max_right _ _) (dist_le ..) dist_nonneg
        (le_max_of_le_right L.coe_nonneg))
  rw [Prod.norm_def] at ha hd
  refine ⟨fun i j => (matrix_entry _ i j).trans (max_le_iff.mp ha).1,?_,(max_le_iff.mp hd).2⟩
  exact fun i j => (matrix_entry (A g s y u p - A g s y v q) i j).trans
    (max_le_iff.mp hd).1

end Curvature.Parabolic.Continuation.Uniqueness
