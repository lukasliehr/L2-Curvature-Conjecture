import Curvature.Exterior.Coefficients.Cartesian
import Curvature.Exterior.GraphFields.Centre
import Curvature.Exterior.LapseEquation.Leaf
import Curvature.Exterior.Pullback.Cartesian

/-!
# Cartesian coefficient estimates in the original labels

For `st:a16-exterior:coefficients`, use one comparison chart at each
centre of the buffer and the rescaled time for the same physical time.
The local second form includes one factor of the length scale. The
lapse error has the opposite sign in the physical conclusion.
-/

open Metric Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Coefficients

open Einstein (SpatialVector)
open GraphFields (centreTime centre_time)
open Initial.Annulus (cNorm)

def B (m : ℕ) := 17 * Cartesian.C m

theorem B_pos (m : ℕ) : 0 < B m :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (Cartesian.one_le m))

variable {p : Parameters} {η t b l : ℝ} {f : Fields} {U : Set SpatialVector}

private theorem centre_spatial (f : Fields) (t : ℝ) (j : ℕ) (c : SpatialVector) :
    (f.scaled (radius j) c).spatial (centreTime j t) - 1 =
      fun y => (f.spatial t - 1) (c + lengthScale (radius j) • y) := by
  funext y
  simp only [Pi.sub_apply,Pi.one_apply,Fields.scaled,Fields.spatial,Function.comp_apply,
    placement_point,centreTime,mul_div_cancel₀ _ (scale_pos (radius_pos j)).ne']

private theorem centre_lapse (f : Fields) (t : ℝ) (j : ℕ) (c : SpatialVector) :
    (f.scaled (radius j) c).lapse (centreTime j t) - 1 =
      fun y => (f.lapse t - 1) (c + lengthScale (radius j) • y) := by
  funext y
  simp only [Pi.sub_apply,Pi.one_apply,Fields.scaled,Fields.lapse,Function.comp_apply,
    placement_point,centreTime,mul_div_cancel₀ _ (scale_pos (radius_pos j)).ne']

variable (d : Input p η f) (ht : t ∈ Icc 0 f.S) (j m : ℕ)
include d ht

private theorem centre_second (c : SpatialVector) :
    cNorm Trajectory.inner m ((f.scaled (radius j) c).k (centreTime j t)) =
      ENNReal.ofReal (lengthScale (radius j)) * cNorm Trajectory.inner m
        (fun y => f.k t (c + lengthScale (radius j) • y)) := by
  have hk := contDiffOn_univ.mp (d.patch ht).smooth_second
  have h := d.scaled_second (radius_pos j) c (centre_time j ht)
  rw [funext h,centreTime,mul_div_cancel₀ _ (scale_pos (radius_pos j)).ne']
  exact Pullback.scale_cNorm (scale_pos (radius_pos j)).le
    (hk.comp (f := fun y : SpatialVector => c + lengthScale (radius j) • y) (by fun_prop)) m

theorem labels_forms (hb : 0 ≤ b)
    (h : ∀ c ∈ U,
      cNorm Trajectory.inner m ((f.scaled (radius j) c).spatial (centreTime j t) - 1) +
        cNorm Trajectory.inner m ((f.scaled (radius j) c).k (centreTime j t)) ≤ ENNReal.ofReal b) :
    scaledNorm (radius j) U m (f.spatial t - 1) +
      ENNReal.ofReal (radius j) * scaledNorm (radius j) U m (f.k t) ≤ ENNReal.ofReal (B m * b) := by
  have hg : ContDiff ℝ ∞ (f.spatial t - 1) :=
    (contDiffOn_univ.mp (d.patch ht).smooth_metric).sub contDiff_const
  have hk := contDiffOn_univ.mp (d.patch ht).smooth_second
  have h₀ := Cartesian.of_local (U := U) (m := m) hg (radius_pos j) hb (fun c hc => by
    have he := le_self_add.trans (h c hc)
    rwa [centre_spatial] at he)
  have h₁ := Cartesian.second (U := U) (m := m) hk (radius_pos j) hb (fun c hc => by
    have he := le_add_self.trans (h c hc)
    rwa [centre_second d ht j m c] at he)
  have hc := zero_le_one.trans (Cartesian.one_le m)
  refine (add_le_add h₀ h₁).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),B]
  congr 1
  ring

theorem labels_lapse (hl : 0 ≤ l)
    (h : ∀ c ∈ U, cNorm Trajectory.inner m
      ((f.scaled (radius j) c).lapse (centreTime j t) - 1) ≤ ENNReal.ofReal l) :
    scaledNorm (radius j) U m (1 - f.lapse t) ≤ ENNReal.ofReal (B m * l) := by
  have hn : ContDiff ℝ ∞ (f.lapse t - 1) := (d.leaf_lapse ht).sub contDiff_const
  rw [show 1 - f.lapse t = fun x => -(f.lapse t - 1) x by
    funext x; exact (neg_sub _ _).symm,Cartesian.neg hn]
  refine (Cartesian.of_local hn (radius_pos j) hl ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans (Cartesian.one_le m)) (by norm_num : (1:ℝ) ≤ 17)) hl))
  intro c hc
  have he := h c hc
  rwa [centre_lapse] at he

/-- Every subset of the closed buffer inherits the estimates with the
same constants and the same two amplitude bounds. -/
theorem labels (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h : ∀ c ∈ buffer (radius j) 3,
      cNorm Trajectory.inner m ((f.scaled (radius j) c).spatial (centreTime j t) - 1) +
        cNorm Trajectory.inner m ((f.scaled (radius j) c).k (centreTime j t)) ≤ ENNReal.ofReal b ∧
      cNorm Trajectory.inner m ((f.scaled (radius j) c).lapse (centreTime j t) - 1) ≤
        ENNReal.ofReal l)
    {U : Set SpatialVector} (hs : U ⊆ buffer (radius j) 3) :
    scaledNorm (radius j) U m (f.spatial t - 1) +
      ENNReal.ofReal (radius j) * scaledNorm (radius j) U m (f.k t) ≤ ENNReal.ofReal (B m * b) ∧
    scaledNorm (radius j) U m (1 - f.lapse t) ≤ ENNReal.ofReal (B m * l) :=
  ⟨labels_forms d ht j m hb (fun c hc => (h c (hs hc)).1),
    labels_lapse d ht j m hl (fun c hc => (h c (hs hc)).2)⟩

end Curvature.Exterior.Coefficients
