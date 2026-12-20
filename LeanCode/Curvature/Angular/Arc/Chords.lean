import Curvature.Angular.Arc.Inverse

/-!
# Chord estimates from the tangent differential

Part 12, Lemma 84.12 (`st:fd119-1:chords`). Apply the upper estimate on a
minimizing source arc. For the lower estimate pull back a minimizing target
arc by the smooth inverse, then apply the lower differential estimate along
that path. Concavity of sine transfers both angle bounds to chords.
-/

open Metric Module Set Real
open scoped Manifold ContDiff

namespace Curvature.Angular

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "S" => sphere (0 : E) 1
local notation "T" => sphere (0 : F) 1

/-- Concavity at zero and monotonicity on the half-angle interval. This
form does not divide by an angle, so both zero angles are included. -/
theorem chord_lower_of_angle {x y : S} {z w : T} {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    (h : k * roundAngle x y ≤ roundAngle z w) :
    k * ‖(x : E) - (y : E)‖ ≤ ‖(z : F) - (w : F)‖ := by
  obtain ⟨ha, ha'⟩ := roundAngle_mem x y
  have hb := (roundAngle_mem z w).2
  have ha'' : roundAngle x y / 2 ∈ Icc (0 : ℝ) π :=
    ⟨by linarith, by linarith [pi_pos]⟩
  have hc : k * sin (roundAngle x y / 2) ≤ sin (k * (roundAngle x y / 2)) := by
    simpa using strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ ha''
      (sub_nonneg.mpr hk.2) hk.1 (sub_add_cancel _ _)
  have hm := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π / 2) ≤ k * (roundAngle x y / 2) by
      linarith [pi_pos, mul_nonneg hk.1 ha''.1])
    (show roundAngle z w / 2 ≤ π / 2 by linarith)
    (show k * (roundAngle x y / 2) ≤ roundAngle z w / 2 by linarith)
  rw [chord_eq, chord_eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc.trans hm) (by norm_num)

variable [Fact (finrank ℝ E = 2 + 1)] [Fact (finrank ℝ F = 2 + 1)]

/-- Upper differential bounds control the round distance. -/
theorem angle_upper_of_differential {f : S → T} (hf : ContMDiff (𝓡 2) (𝓡 2) 1 f)
    {K : ℝ} (hdf : ∀ x v, ‖tangentIncl (f x) (mfderiv (𝓡 2) (𝓡 2) f x v)‖ ≤
      K * ‖tangentIncl x v‖) (x y : S) :
    roundAngle (f x) (f y) ≤ K * roundAngle x y := by
  obtain ⟨c, ha, hb, hreg, hs, _, _⟩ := exists_shortest_arc x y
  have hc := sphere_curve_contMDiff (c := c) (hreg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have h := roundAngle_le_of_speed_bound (show (0 : ℝ) ≤ 1 from zero_le_one)
    (hf.comp hc) (image_speed hf hdf hc hs)
  simpa [ha, hb] using h

/-- The inverse image of a minimizing target arc gives the lower bound. -/
theorem angle_lower_of_differential (d : Diffeomorph (𝓡 2) (𝓡 2) S T ∞)
    {k : ℝ} (hk : 0 < k)
    (hdf : ∀ x v, k * ‖tangentIncl x v‖ ≤
      ‖tangentIncl (d x) (mfderiv (𝓡 2) (𝓡 2) d x v)‖) (x y : S) :
    k * roundAngle x y ≤ roundAngle (d x) (d y) := by
  obtain ⟨γ, ha, hb, hreg, hs, _, _⟩ := exists_shortest_arc (d x) (d y)
  let c := d.symm ∘ γ
  have hγ := sphere_curve_contMDiff (c := γ) (hreg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c := (d.symm.contMDiff.of_le (by simp)).comp hγ
  have hd := d.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hspeed (t) : ‖deriv (fun s ↦ (c s : E)) t‖ ≤ k⁻¹ * roundAngle (d x) (d y) := by
    apply (le_inv_mul_iff₀ hk).mpr
    have h := hdf (c t) (sphereVelocity c t)
    rw [tangentIncl_velocity hc, ← deriv_sphere_map hc hd] at h
    simpa [c, hs] using h
  have h := roundAngle_le_of_speed_bound (show (0 : ℝ) ≤ 1 from zero_le_one) hc hspeed
  apply (le_inv_mul_iff₀ hk).mp
  simpa [c, ha, hb] using h

/-- Lemma 84.12, the same smooth map is a diffeomorphism and satisfies
the two sharp multiplicative chord estimates. -/
theorem sphere_chords {f : S → T} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    {e : ℝ} (he0 : 0 ≤ e) (he : e < 1)
    (h : ∀ x v, (1 - e) * ‖tangentIncl x v‖ ≤
      ‖tangentIncl (f x) (mfderiv (𝓡 2) (𝓡 2) f x v)‖ ∧
      ‖tangentIncl (f x) (mfderiv (𝓡 2) (𝓡 2) f x v)‖ ≤ (1 + e) * ‖tangentIncl x v‖) :
    (∃ d : Diffeomorph (𝓡 2) (𝓡 2) S T ∞, ⇑d = f) ∧
    ∀ x y : S, (1 - e) * ‖(x : E) - (y : E)‖ ≤ ‖(f x : F) - (f y : F)‖ ∧
      ‖(f x : F) - (f y : F)‖ ≤ (1 + e) * ‖(x : E) - (y : E)‖ := by
  have hk : 0 < 1 - e := sub_pos.mpr he
  have hK : 0 < 1 + e := by linarith
  have hinj (x : S) : Function.Injective (mfderiv (𝓡 2) (𝓡 2) f x) := by
    intro v w hvw
    have hle := (h x (v - w)).1
    rw [map_sub (mfderiv _ _ _ _), hvw, sub_self, map_zero, norm_zero] at hle
    have hzero : ‖tangentIncl x (v - w)‖ ≤ 0 :=
      le_of_not_gt fun hpos ↦ (mul_pos hk hpos).not_ge hle
    exact sub_eq_zero.mp (tangentIncl_injective x ((norm_le_zero_iff.mp hzero).trans
      (map_zero _).symm))
  obtain ⟨d, rfl⟩ := sphere_inverse hf hinj hK.le (by linarith) (fun x v ↦ (h x v).2)
  refine ⟨⟨d, rfl⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · exact chord_lower_of_angle ⟨hk.le, by linarith⟩
      (angle_lower_of_differential d hk (fun x v ↦ (h x v).1) x y)
  · have hi : (1 + e)⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hK.le, inv_le_one_of_one_le₀ (by linarith)⟩
    exact (inv_mul_le_iff₀ hK).mp (chord_lower_of_angle hi ((inv_mul_le_iff₀ hK).mpr
      (angle_upper_of_differential (hf.of_le (by simp)) (fun x v ↦ (h x v).2) x y)))

end Curvature.Angular
