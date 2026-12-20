import Curvature.Harmonic.LocalGluing.Estimates
import Curvature.Harmonic.Gluing.Smooth
import Curvature.Harmonic.Margin

/-!
# A uniform neighbourhood for local inversion

In `st:fd019-3:local-gluing`, lift two nearby coordinates into the
same sample chart, use its full buffer, and pass both distance bounds
to the Euclidean limit. All comparisons take place within charts.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

/-- A buffer at u as wide as the distance to v gives the sharp lower
bound, without the factor two needed for arbitrary pairs. -/
theorem coordinate_bounds (a : A) {u v : X} (hu : u ∈ ball 0 (2*s))
    (hv : v ∈ ball 0 (2*s)) (hd : dist u v ≤ 2*s - ‖u‖) :
    dist u v / Real.sqrt (Real.exp ε) ≤ dist (D.h a u) (D.h a v) ∧
    dist (D.h a u) (D.h a v) ≤ Real.sqrt (Real.exp ε) * dist u v := by
  have ht := (D.distances a a).tendsto_at (x := (u,v)) ⟨hu,hv⟩
  have hm (n) := (D.target a n).symm.subset
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [D.finite a a] with n hn
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (hn u hu v hv).ne]
    by_contra! h
    obtain ⟨z,hz,he⟩ := buffer_ball (hg _) (D.atlas a n) (Real.exp_pos ε)
      (D.comparison a n) (D.target a n) hu hd h
    have hz' : z ∈ ball 0 (2*s) := ball_subset_ball' (by rw [dist_zero_right]; linarith) hz
    have hzv := (D.χ a n).symm.injOn (hm n hz') (hm n hv) he
    rwa [hzv,mem_ball',lt_self_iff_false] at hz
  · apply le_of_tendsto ht
    filter_upwards with n
    have hu' := hm n hu
    have hv' := hm n hv
    have h := upper_distance (hg _) (D.atlas a n) (Real.exp_pos ε) (D.comparison a n)
      (hm n) ((D.χ a n).map_target hu') ((D.χ a n).map_target hv')
      (by rwa [(D.χ a n).right_inv hu']) (by rwa [(D.χ a n).right_inv hv'])
    rw [(D.χ a n).right_inv hu',(D.χ a n).right_inv hv',norm_sub_rev,← dist_eq_norm] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

variable {κ : ℝ} {w : X}

private theorem near_bounds (a : A) (hs : κ ≤ s/4) (hw : ball w κ ⊆ ball 0 (3*s/2))
    {u v : X} (hu : u ∈ ball w κ) (hv : v ∈ ball w κ) :
    dist u v / Real.sqrt (Real.exp ε) ≤ dist (D.h a u) (D.h a v) ∧
    dist (D.h a u) (D.h a v) ≤ Real.sqrt (Real.exp ε) * dist u v := by
  have hsub : ball w κ ⊆ ball 0 (2*s) :=
    hw.trans (ball_subset_ball (by linarith [D.positive]))
  refine D.coordinate_bounds a (hsub hu) (hsub hv) ?_
  linarith [mem_ball_zero_iff.mp (hw hu),mem_ball.mp hu,mem_ball'.mp hv,dist_triangle u w v]

theorem near_subset (a : A) (hκ : 0 < κ) (hs : κ ≤ s/4)
    (hq : κ ≤ 1 / (4 * Real.sqrt (Real.exp ε))) (hw : w ∈ ball 0 s)
    (hh : ‖D.h a w‖ ≤ 33/4) : ball w κ ⊆ D.patch a := by
  have hsub : ball w κ ⊆ ball 0 (3*s/2) := ball_subset_ball' (by linarith [mem_ball.mp hw])
  intro u hu
  refine ⟨hsub hu,mem_ball_zero_iff.mpr ?_⟩
  have hd := (D.near_bounds a hs hsub hu (mem_ball_self hκ)).2
  have h := (dist_triangle (D.h a u) (D.h a w) 0)
  rw [dist_zero_right,dist_zero_right] at h
  rw [le_div_iff₀ (by positivity)] at hq
  have h' := mul_le_mul_of_nonneg_left (mem_ball.mp hu).le (Real.sqrt_nonneg (Real.exp ε))
  linarith

/-- The radius can be arbitrarily small. The inverse bound is independent
of that radius, even for centres near the edge of the patch. -/
theorem localMap_ball (a : A) (n : ℕ) (hκ : 0 < κ) (hs : κ ≤ s/4)
    (hsub : ball w κ ⊆ D.patch a)
    (hb : ∀ u ∈ D.patch a, ‖fderiv ℝ (D.localMap a n - ⇑(D.h a)) u‖ ≤
      1 / (2 * Real.sqrt (Real.exp ε))) :
    (fderiv ℝ (D.localMap a n) w).IsInvertible ∧
      ‖(fderiv ℝ (D.localMap a n) w).inverse‖ ≤ 2 * Real.sqrt (Real.exp ε) ∧
      InjOn (D.localMap a n) (ball w κ) := by
  let C := 1 / (2 * Real.sqrt (Real.exp ε))
  have hC : 0 < C := by unfold C; positivity
  have htwo := hsub.trans (D.patch_subset a)
  have hl (u) (hu : u ∈ ball w κ) (v) (hv : v ∈ ball w κ) :
      2*C * dist u v ≤ dist (D.h a u) (D.h a v) := by
    refine le_trans (le_of_eq ?_) (D.near_bounds a hs (hsub.trans inter_subset_left) hu hv).1
    unfold C
    ring
  have hf (u) (hu : u ∈ ball w κ) :=
    ((D.localMap_smooth a n).contDiffAt (isOpen_ball.mem_nhds (htwo hu))).differentiableAt
      (by simp)
  have hd (u) (hu : u ∈ ball w κ) :=
    ((D.regular a).contDiffAt ((D.h a).open_source.mem_nhds
      ((D.source a).symm.subset (htwo hu)))).differentiableAt (by simp)
  have hlow := LocalGluing.perturbation_lower hl (fun u hu => (hf u hu).sub (hd u hu))
    (fun u hu => hb u (hsub hu))
  obtain ⟨hi,hi'⟩ := LocalGluing.invertible_of_lower hκ hC (hf w (mem_ball_self hκ)) hlow
  refine ⟨hi,by simpa only [C,one_div,inv_inv] using hi',?_⟩
  intro u hu v hv he
  have h := hlow u hu v hv
  rw [he,dist_self] at h
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hC) dist_nonneg)

theorem inverse_near (a : A) (n : ℕ) (hκ : 0 < κ) (hs : κ ≤ s/4)
    (hq : κ ≤ 1 / (4 * Real.sqrt (Real.exp ε))) (hw : w ∈ ball 0 s)
    (hh : ‖D.h a w‖ ≤ 33/4)
    (hb : ∀ u ∈ D.patch a, ‖fderiv ℝ (D.localMap a n - ⇑(D.h a)) u‖ ≤
      1 / (2 * Real.sqrt (Real.exp ε))) :
    (mfderiv I I (D.glued n) ((D.χ a n).symm w)).IsInvertible ∧
    InjOn (D.glued n) ((hg (D.start+n)).spatialBall ((D.χ a n).symm w)
      (κ / Real.sqrt (Real.exp ε))) := by
  have hsub := D.near_subset a hκ hs hq hw hh
  obtain ⟨hi,_,hinj⟩ := D.localMap_ball a n hκ hs hsub hb
  refine ⟨LocalGluing.invertible_in_chart (D.atlas a n) (D.small_target a n hw) hi,?_⟩
  have hm := buffer_ball (hg _) (D.atlas a n) (Real.exp_pos ε) (D.comparison a n)
    (D.target a n) (D.patch_subset a (hsub (mem_ball_self hκ))) (σ := κ)
    (by linarith [mem_ball_zero_iff.mp hw])
  intro x hx y hy hxy
  obtain ⟨u,hu,rfl⟩ := hm hx
  obtain ⟨v,hv,rfl⟩ := hm hy
  exact congrArg (D.χ a n).symm (hinj hu hv hxy)

end Curvature.Harmonic.EuclideanData
