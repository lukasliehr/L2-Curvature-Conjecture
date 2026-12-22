import Curvature.Initial.RoundCaps
import Curvature.Initial.EntireGraph.Metric
import Curvature.Initial.DiagonalCaps.Geometry

/-!
# Separated chordal cap normals

Lemma `st:fd089-2:caps`. The bound on the differential of the
normal error is an operator bound on the round tangent plane. The
metric is used only pointwise and has no regularity requirement.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SeparatedNormals
open Angular (Sphere Space)
open RicciCoordinates (Mat form)
open Parabolic.Graph (Field)

variable {ν ν' w z : Sphere} {ρ A ε η Λ c L : ℝ} {N : Sphere → Space}

theorem difference (hs : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 N) (ha : 0 ≤ A * ε)
    (hd : ∀ w, ‖RoundCaps.differential (fun v => N v - v.val) w‖ ≤ 2*A*ε/π)
    (w z : Sphere) :
    ‖(N w - N z) - (w.val - z.val)‖ ≤ A*ε * dist w z := by
  have hh : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 (fun v => N v - v.val) :=
    hs.sub contMDiff_coe_sphere
  rw [sub_sub_sub_comm]
  refine (RoundCaps.increment hh hd z w).trans
    ((mul_le_mul_of_nonneg_left (RoundCaps.dist_le z w) ?_).trans_eq ?_)
  · exact div_nonneg (by linarith) Real.pi_pos.le
  · have := Real.pi_pos
    field_simp

theorem chord (hρ : 4*ρ ≤ dist ν ν') (hw : dist w ν ≤ ρ) (hz : dist z ν' ≤ ρ) :
    dist ν ν'/2 ≤ dist w z ∧ dist w z ≤ 3*dist ν ν'/2 := by
  constructor
  · linarith [dist_triangle ν w ν',dist_triangle w z ν',dist_comm w ν]
  · linarith [dist_triangle w ν z,dist_triangle ν ν' z,dist_comm z ν']

theorem difference_bounds (hs : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 N) (ha : 0 ≤ A * ε)
    (hd : ∀ w, ‖RoundCaps.differential (fun v => N v - v.val) w‖ ≤ 2*A*ε/π)
    (he : A*ε ≤ 1/4) (hρ : 4*ρ ≤ dist ν ν') (hw : dist w ν ≤ ρ) (hz : dist z ν' ≤ ρ) :
    3*dist ν ν'/8 ≤ ‖N w - N z‖ ∧ ‖N w - N z‖ ≤ 15*dist ν ν'/8 := by
  obtain ⟨hl,hu⟩ := chord hρ hw hz
  have hi := (abs_norm_sub_norm_le (N w - N z) (w.val - z.val)).trans
    ((difference hs ha hd w z).trans (mul_le_mul_of_nonneg_right he dist_nonneg))
  rw [show ‖w.val - z.val‖ = dist w z by rw [Subtype.dist_eq,dist_eq_norm]] at hi
  constructor <;> linarith [(abs_le.mp hi).1,(abs_le.mp hi).2]

theorem sum_lower (hv : ∀ w, ‖N w - w.val‖ ≤ A * ε)
    (he : A * ε ≤ η/8) (ho : η ≤ ‖ν.val + ν'.val‖) (hρ : ρ ≤ η/4)
    (hw : dist w ν ≤ ρ) (hz : dist z ν' ≤ ρ) : η/4 ≤ ‖N w + N z‖ := by
  have hu : ‖N w - ν.val‖ ≤ A*ε + ρ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ w.val _).trans (add_le_add (hv _) ?_)
    rwa [Subtype.dist_eq,dist_eq_norm] at hw
  have hu' : ‖N z - ν'.val‖ ≤ A*ε + ρ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ z.val _).trans (add_le_add (hv _) ?_)
    rwa [Subtype.dist_eq,dist_eq_norm] at hz
  have hh := abs_norm_sub_norm_le (N w + N z) (ν.val + ν'.val)
  rw [add_sub_add_comm] at hh
  linarith [(abs_le.mp hh).1,norm_add_le (N w - ν.val) (N z - ν'.val)]

theorem metric {g : Mat 3} (hg : g.PosDef) (hb : EntireGraph.Comparable g)
    {V W : Space} (hu : form g V V = 1) (hv : form g W W = 1)
    {d : ℝ} (hd : 0 ≤ d) (hη : 0 < η) (hlo : 3*d/8 ≤ ‖V-W‖)
    (hhi : ‖V-W‖ ≤ 15*d/8) (hs : η/4 ≤ ‖V+W‖) :
    η^2/64 ≤ 1 + form g V W ∧ η^2/2048 * d^2 ≤ 1 - (form g V W)^2 ∧
      1 - (form g V W)^2 ≤ 8*d^2 := by
  have he := RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hg.isHermitian) W V
  have h₁ := hb (V-W)
  have h₂ := (hb (V+W)).1
  simp only [map_sub,map_add,sub_apply,add_apply,he,hu,hv] at h₁ h₂
  have ha : η^2/64 ≤ 1 + form g V W := by
    linarith only [h₂,pow_le_pow_left₀ (by positivity) hs 2]
  have hl : d^2/32 ≤ 1 - form g V W := by
    linarith only [h₁.1,pow_le_pow_left₀ (by positivity) hlo 2,sq_nonneg d]
  have ht : 1 - form g V W ≤ 4*d^2 := by
    linarith only [h₁.2,pow_le_pow_left₀ (norm_nonneg _) hhi 2,sq_nonneg d]
  have hn : 0 ≤ 1 - form g V W := le_trans (by positivity) hl
  have hu' : 1 + form g V W ≤ 2 := by linarith
  rw [show 1 - (form g V W)^2 = (1 + form g V W) * (1 - form g V W) by ring]
  refine ⟨ha,?_,?_⟩
  · exact (show η^2/2048 * d^2 = (η^2/64)*(d^2/32) by ring).trans_le
      (mul_le_mul ha hl (by positivity) ((by positivity : 0 ≤ η^2/64).trans ha))
  · exact (mul_le_mul hu' ht hn (by norm_num)).trans_eq (by ring)

theorem at_point {g : Mat 3} (hg : g.PosDef) (hb : EntireGraph.Comparable g)
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 N) (hu : ∀ w, form g (N w) (N w) = 1)
    (hA : 1 ≤ A) (hε : 0 < ε) (hv : ∀ w, ‖N w - w.val‖ ≤ A * ε)
    (hd : ∀ w, ‖RoundCaps.differential (fun v => N v - v.val) w‖ ≤ 2*A*ε/π)
    (he : A*ε ≤ 1/4) (hη : 0 < η)
    (hsep : 4*ρ ≤ dist ν ν') (ho : η ≤ ‖ν.val + ν'.val‖) (hr : ρ ≤ η/4)
    (hsmall : A*ε ≤ η/8) (hw : dist w ν ≤ ρ) (hz : dist z ν' ≤ ρ) :
    η^2/64 ≤ 1 + form g (N w) (N z) ∧ η^2/2048 * dist ν ν'^2 ≤ 1 - form g (N w) (N z)^2 ∧
      1 - form g (N w) (N z)^2 ≤ 8 * dist ν ν'^2 := by
  obtain ⟨hl,ht⟩ := difference_bounds hs (mul_nonneg (zero_le_one.trans hA) hε.le) hd he hsep hw hz
  exact metric hg hb (hu w) (hu z) dist_nonneg hη hl ht (sum_lower hv hsmall ho hr hw hz)

theorem separated {g : Field} {N : Space × Sphere → Space} (hg : ∀ x, (g x).PosDef)
    (hb : ∀ x, EntireGraph.Comparable (g x))
    (hs : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Space) ∞ N)
    (hu : ∀ x w, form (g x) (N (x,w)) (N (x,w)) = 1)
    (hA : 1 ≤ A) (hε : 0 < ε) (hv : ∀ x w, ‖N (x,w) - w.val‖ ≤ A * ε)
    (hd : ∀ x w, ‖RoundCaps.differential (fun v => N (x,v) - v.val) w‖ ≤ 2*A*ε/π)
    (he : A*ε ≤ 1/4) (hη : 0 < η) (hΛ : 1 ≤ Λ) (_hc : 1 ≤ c) (hL : 4*c ≤ L)
    (hsep : L * (√Λ)⁻¹ ≤ dist ν ν') (ho : η ≤ ‖ν.val + ν'.val‖)
    (hr : c * (√Λ)⁻¹ ≤ min (1/4) (η/4)) (hsmall : A*ε ≤ η/8)
    (x : Space) (hw : dist w ν ≤ c * (√Λ)⁻¹) (hz : dist z ν' ≤ c * (√Λ)⁻¹) :
    η^2/64 ≤ 1 + form (g x) (N (x,w)) (N (x,z)) ∧
      η^2/2048 * dist ν ν'^2 ≤ 1 - form (g x) (N (x,w)) (N (x,z))^2 ∧
      1 - form (g x) (N (x,w)) (N (x,z))^2 ≤ 8 * dist ν ν'^2 := by
  have hp := zero_lt_one.trans_le hΛ
  have hρ : 4 * (c * (√Λ)⁻¹) ≤ dist ν ν' := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hL (by positivity)).trans hsep
  exact at_point (N := fun w => N (x,w)) (hg x) (hb x)
    ((hs.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp))
    (hu x) hA hε (hv x) (hd x) he hη hρ ho (le_min_iff.mp hr).2 hsmall hw hz

theorem pair {S : DiagonalCaps.Caps} (D : DiagonalCaps.Pair S) (G : DiagonalCaps.Geometry)
    (hs : ∀ x, ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 (fun w => G.N w x))
    (hA : 1 ≤ A) (hε : 0 < ε) (hv : ∀ x w, ‖G.N w x - w.val‖ ≤ A * ε)
    (hd : ∀ x w, ‖RoundCaps.differential (fun v => G.N v x - v.val) w‖ ≤ 2*A*ε/π)
    (he : A*ε ≤ 1/4) (hη : 0 < η) (ho : η ≤ ‖D.left.center.val + D.right.center.val‖)
    (hr : S.c * S.scale ≤ η/4) (hsmall : A*ε ≤ η/8) :
    D.P3 G (η^2/64) (η^2/2048) 8 := by
  have hρ : 4 * (S.c * S.scale) ≤ D.distance := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right D.lower S.scale_pos.le).trans D.separated
  refine ⟨⟨by positivity,by positivity,by norm_num⟩,fun x w hw z hz => ?_⟩
  exact at_point (N := fun w => G.N w x) (G.positive x) (G.elliptic x) (hs x)
    (fun w => G.unit w x) hA hε (hv x) (hd x) he hη hρ ho hr hsmall
    (mem_closedBall.mp hw) (mem_closedBall.mp hz)

end Curvature.Initial.SeparatedNormals
