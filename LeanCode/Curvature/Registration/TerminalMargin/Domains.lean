import Curvature.Registration.MatchedData.Basic
import Curvature.Measure.Coarea.Boundary
import Curvature.Geometry.LocalInverse

/-!
# Compact and open domains of the terminal comparison

Part 6, `st:registration:comparison-margin:terminal`. The open domain
has a spatial margin of θ/4. Its two closed time faces are included.
The larger domain used for all derivative estimates has margin θ/2.
-/

open Filter Set Metric
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Model)

namespace CapParameters

variable (p : CapParameters)

def r₀ (s : ℝ) := p.R₀+p.Cb*s
def comparisonDomain : Set Model :=
  {z | z.1 ∈ Icc p.b₀ 0 ∧ ‖z.2‖ ≤ p.r₀ z.1}
def marginDomain := ballDomain p.b₀ 0 (fun s => p.r₀ s+p.θ/4)
def compactDomain : Set Model :=
  {z | z.1 ∈ Icc p.b₀ 0 ∧ ‖z.2‖ ≤ p.r₀ z.1+p.θ/4}

theorem r₀_eq {s : ℝ} (hs : s ≤ 0) : p.r₀ s = p.R₀-p.Cb*|s| := by
  rw [r₀,abs_of_nonpos hs,mul_neg,sub_neg_eq_add]

theorem r₀_increasing : StrictMono p.r₀ := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left h p.Cb_pos) _

theorem r₀_bounds {s : ℝ} (hs : s ∈ Icc p.b₀ 0) : p.R₀/2 ≤ p.r₀ s ∧ p.r₀ s ≤ p.R₀ := by
  have h₁ := (le_max_right (-p.ℓ) (-p.c)).trans hs.1
  have h₂ := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) p.Cb_pos)).mp
    (show p.c ≤ p.R₀/(2*p.Cb) from min_le_right _ _)
  unfold r₀
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ p.Cb_pos.le],
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.Cb_pos.le hs.2)⟩

theorem r₀_pos {s : ℝ} (hs : s ∈ Icc p.b₀ 0) : 0 < p.r₀ s :=
  (half_pos p.radius_pos).trans_le (p.r₀_bounds hs).1

theorem comparison_subset : p.comparisonDomain ⊆ p.marginDomain :=
  fun _ hz => ⟨hz.1,hz.2.trans_lt (lt_add_of_pos_right _ (by have := p.theta_pos; positivity))⟩

theorem margin_subset : p.marginDomain ⊆ p.compactDomain := fun _ hz => ⟨hz.1,hz.2.le⟩

theorem compact_subset : p.compactDomain ⊆ p.Eplus p.b₀ := by
  intro z hz
  refine ⟨hz.1,hz.2.trans_lt ?_⟩
  unfold r₀ r R
  linarith [p.theta_pos]

theorem domain_compact : IsCompact p.compactDomain := by
  have hc : IsClosed p.compactDomain := (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le continuous_snd.norm (by unfold r₀; fun_prop))
  refine (isCompact_Icc.prod (isCompact_closedBall (0:X) (p.R₀+p.θ/4))).of_isClosed_subset hc
    (fun z hz => ⟨hz.1,mem_closedBall_zero_iff.mpr ?_⟩)
  exact hz.2.trans (add_le_add_left (p.r₀_bounds hz.1).2 _)

theorem margin_relative :
    ∃ V : Set Model, IsOpen V ∧ p.marginDomain = V ∩ (Icc p.b₀ 0 ×ˢ univ) := by
  refine ⟨{z | ‖z.2‖ < p.r₀ z.1+p.θ/4},isOpen_lt continuous_snd.norm
    (by unfold r₀; fun_prop),?_⟩
  ext z
  simp [marginDomain,ballDomain,and_comm]

theorem retained {x : X} (hx : ‖x‖ ≤ p.r₀ p.b₀) {s : ℝ} (hs : s ∈ Icc p.b₀ 0) :
    (s,x) ∈ p.comparisonDomain := ⟨hs,hx.trans (p.r₀_increasing.monotone hs.1)⟩

theorem retained_large {x : X} (hx : ‖x‖ ≤ p.r₀ p.b₀) {s : ℝ} (hs : s ∈ Icc p.b₀ 0) :
    (s,x) ∈ p.Eplus p.b₀ :=
  p.compact_subset (p.margin_subset (p.comparison_subset (p.retained hx hs)))

theorem segment {x : X} {u v : ℝ} (hu : (u,x) ∈ p.Eplus p.b₀) (hv : (v,x) ∈ p.Eplus p.b₀) :
    MapsTo (fun s => (s,x)) (Icc u v) (p.Eplus p.b₀) := by
  intro s hs
  refine ⟨⟨hu.1.1.trans hs.1,hs.2.trans hv.1.2⟩,hu.2.trans_le ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs.1 p.Cb_pos.le) _

theorem speed_lt : p.C₁ < p.Cb := by linarith [p.margin,le_max_left p.C₁ (5*p.C₀)]

theorem forward_margin {u v : ℝ} (huv : u ≤ v) {x : X} (hx : ‖x‖ < p.r₀ u)
    {w : ℝ} (hw : w ∈ uIcc u v) : ‖x‖ + p.C₁*|w-u| < p.r₀ w := by
  rw [uIcc_of_le huv] at hw
  rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
  unfold r₀ at *
  linarith [mul_le_mul_of_nonneg_right p.speed_lt.le (sub_nonneg.mpr hw.1)]

theorem backward_margin {r : ℝ} (hr : r+(p.C₁+p.Cb)*|p.b₀| < p.R₀)
    {x : X} (hx : ‖x‖ < r) {w : ℝ} (hw : w ∈ Icc p.b₀ 0) :
    ‖x‖ + p.C₁*|w| < p.r₀ w := by
  rw [p.r₀_eq hw.2]
  have hw' : |w| ≤ |p.b₀| := by
    rw [abs_of_nonpos hw.2,abs_of_nonpos p.b₀_neg.le]
    exact neg_le_neg hw.1
  linarith [mul_le_mul_of_nonneg_left hw' (add_nonneg p.rate_pos.le p.Cb_pos.le)]

end CapParameters
end Curvature.Registration
