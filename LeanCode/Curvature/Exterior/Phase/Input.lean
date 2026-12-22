import Curvature.Exterior.Phase.Chart.Basic
import Curvature.Exterior.PhaseInput
import Curvature.Exterior.PhaseScales
import Curvature.Exterior.Coefficients.Family
import Curvature.Exterior.Coefficients.Cartesian.Scale
import Curvature.Exterior.LapseEquation.Leaf

/-!
# Physical coefficient bounds in the scaled phase coordinates

Step 1 of `st:a16-exterior:phase`. The two defect bounds cost one
factor 3^m each when changing from Cartesian partials to full operator
jets. The second form retains its original factor of the inverse
radius. Every slice is evaluated at the same physical time.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Phase

open Angular (Space)
open Optical.NormalData (Family)
open Optical.JetProducts (jet)
open Coefficients.Cartesian (jet_of_scaledNorm)
open PhaseScales (one_le_radius)

variable {p : Parameters} {η R₀ : ℝ} {f : Fields} {u : Family}
    {B : ℕ → ℝ} {j m : ℕ}

private theorem remove_radius {R b : ℝ} {a : ℝ≥0∞}
    (hR : 0 < R) (h : ENNReal.ofReal R * a ≤ ENNReal.ofReal b) :
    a ≤ ENNReal.ofReal (b / R) := by
  rw [ENNReal.ofReal_div_of_pos hR,ENNReal.le_div_iff_mul_le
    (.inl (ENNReal.ofReal_pos.mpr hR).ne') (.inr ENNReal.ofReal_ne_top),mul_comm]
  exact h

theorem slice_coefficients (d : Input p η f)
    (hB : 0 < B m) (h : Coefficients.Bounds f η j m (buffer (radius j) 3) (B m))
    {t : ℝ} (ht : t ∈ Icc 0 f.S) {Y : Space} (hy : radius j • Y ∈ buffer (radius j) 3) :
    jet m (fun y => (f.spatial t - 1) (radius j • y)) Y +
      jet m (fun y => (f.lapse t - 1) (radius j • y)) Y ≤
        PhaseScales.D B m * f.enlarged η j ∧
      jet m (fun y => f.k t (radius j • y)) Y ≤
        PhaseScales.D B m * f.enlarged η j / radius j := by
  have hr := radius_pos j
  have he := PhaseScales.enlarged_nonneg d j
  have hc := mul_nonneg hB.le he
  have hh := h.forms t ht
  have hg : ContDiff ℝ ∞ (f.spatial t - 1) :=
    (contDiffOn_univ.mp (d.patch ht).smooth_metric).sub contDiff_const
  have hk := contDiffOn_univ.mp (d.patch ht).smooth_second
  have hn : ContDiff ℝ ∞ (1 - f.lapse t) :=
    contDiff_const.sub (d.leaf_lapse ht)
  have hn' : scaledNorm (radius j) (buffer (radius j) 3) m (f.lapse t - 1) ≤
      ENNReal.ofReal (B m * f.enlarged η j) := by
    have eh : f.lapse t - 1 = fun x => -(1 - f.lapse t) x := by
      funext x
      simp only [Pi.sub_apply,neg_sub]
    rw [eh,Coefficients.Cartesian.neg hn]
    exact (h.lapse t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (PhaseScales.lapse_le d j) hB.le))
  have h₁ := jet_of_scaledNorm hg hr hc (le_self_add.trans hh) hy
  have h₂ := jet_of_scaledNorm (u := f.lapse t - 1)
    ((d.leaf_lapse ht).sub contDiff_const) hr hc hn' hy
  have h₃ := jet_of_scaledNorm hk hr (div_nonneg hc hr.le)
    (remove_radius hr (le_add_self.trans hh)) hy
  have hb := mul_le_mul_of_nonneg_right (PhaseScales.le_D B m) he
  have hsum : 3^m * (B m * f.enlarged η j) + 3^m * (B m * f.enlarged η j) ≤
      PhaseScales.D B m * f.enlarged η j := le_trans (le_of_eq (by ring)) hb
  refine ⟨(add_le_add h₁ h₂).trans hsum,?_⟩
  have hs' : 3^m * (B m * f.enlarged η j) ≤ PhaseScales.D B m * f.enlarged η j :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  exact h₃.trans ((mul_div_assoc _ _ _).symm.trans_le (div_le_div_of_nonneg_right hs' hr.le))

theorem coefficients (d : Input p η f) (hu : PhaseInput f R₀ u)
    (hB : 0 < B m) (h : Coefficients.Bounds f η j m (buffer (radius j) 3) (B m)) :
    Chart.Coefficients (d.phase hu (one_le_radius j)) m (PhaseScales.D B m)
      (f.enlarged η j) := by
  intro s hs Y hY
  obtain ⟨ht,hy⟩ := PhaseScales.physical hs hY
  have heq : WaveJets.kR (d.phase hu (one_le_radius j)) s =
      fun y => f.k (radius j * s) (radius j • y) := by
    funext y
    rw [WaveJets.kR,d.phase_k hu (one_le_radius j) ht]
  rw [heq]
  exact slice_coefficients d hB h ht hy

end Curvature.Exterior.Phase
