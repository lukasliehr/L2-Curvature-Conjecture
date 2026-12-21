import Curvature.Graph.AEAtlas.Basic
import Curvature.WaveAtlas.EndCaps
import Curvature.Weighted.Elliptic.Potential.Cutoff

/-!
# The partition member and weight of the single end

For `st:fd030-3:ae-atlas`, the closed tail at 5H/4 is contained
in the original end. This permits smooth zero extension, including
at every point outside that chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X)
open WaveAtlas (Layout)
open Weighted.Elliptic (CoreAtlas)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r H : ℝ} {N : ℕ}


namespace Exterior

open Weighted.Elliptic (cutoff)
open Weighted.Elliptic.Far (cutoffAt cutoff_zero cutoff_one cutoff_smooth)

variable (E : Layout Y r H N)

def extend (f : X → ℝ) : Y → ℝ := E.Φ.source.indicator (f ∘ E.Φ)

def ζ := extend E (cutoffAt H)

def w (p : Y) := 1 + extend E (fun y => cutoffAt H y * (Weighted.weight y-1)) p

theorem extend_on {p : Y} (hp : p ∈ E.Φ.source) (f : X → ℝ) :
    extend E f p = f (E.Φ p) := indicator_of_mem hp _

theorem extend_off {p : Y} (hp : p ∉ E.Φ.source) (f : X → ℝ) :
    extend E f p = 0 := indicator_of_notMem hp _

theorem range (p : Y) : ζ E p ∈ Icc (0:ℝ) 1 := by
  by_cases hp : p ∈ E.Φ.source
  · rw [ζ,extend_on E hp]
    exact cutoff.2.1 _
  rw [ζ,extend_off E hp]
  exact ⟨le_rfl,zero_le_one⟩

theorem plateau (p : Y) (hp : p ∈ Green.endTail E.Φ (2*H)) : ζ E p = 1 := by
  rw [ζ,extend_on E hp.1]
  exact cutoff_one E.R_ge (le_of_lt hp.2)

theorem weight_one (p : Y) : 1 ≤ w E p := by
  by_cases hp : p ∈ E.Φ.source
  · rw [w,extend_on E hp]
    exact le_add_of_nonneg_right (mul_nonneg (cutoff.2.1 _).1
      (sub_nonneg.mpr (Weighted.weight_ge_one _)))
  rw [w,extend_off E hp,add_zero]

theorem weight_end (x : X) (hx : 2*H ≤ ‖x‖) : w E (E.Φ.symm x) = Weighted.weight x := by
  have ht : x ∈ E.Φ.target := by
    rw [E.end_target]
    exact lt_of_lt_of_le (by linarith [E.R_ge] : H < 2*H) hx
  rw [w,extend_on E (E.Φ.map_target ht),E.Φ.right_inv ht,cutoff_one E.R_ge hx,one_mul,
    add_sub_cancel]

variable [T2Space Y] [NoncompactSpace Y]

theorem support_extend {f : X → ℝ} (hz : ∀ x, ‖x‖ ≤ 5/4*H → f x = 0) :
    tsupport (extend E f) ⊆ E.Φ.source := by
  have hh : H < 5/4*H := by linarith [E.R_ge]
  have hs : Function.support (extend E f) ⊆ Green.closedTail E.Φ (5/4*H) := by
    intro p hp
    have hm : p ∈ E.Φ.source := by_contra fun hn => hp (extend_off E hn _)
    refine ⟨hm,le_of_not_gt (fun h => hp ?_)⟩
    rw [extend_on E hm,hz _ h.le]
  exact (closure_minimal hs (E.tail_closed hh)).trans (fun _ hx => hx.1)

theorem smooth_extend {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x, ‖x‖ ≤ 5/4*H → f x = 0) :
    ContMDiff S R ∞ (extend E f) := by
  intro p
  by_cases hp : p ∈ E.Φ.source
  · apply ((hf.contMDiff _).comp p (contMDiffAt_of_mem_maximalAtlas E.end_atlas hp)).congr_of_eventuallyEq
    exact (E.Φ.open_source.eventually_mem hp).mono fun _ hy => extend_on E hy f
  exact contMDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (support_extend E hz h)))

theorem support : tsupport (ζ E) ⊆ E.Φ.source :=
  support_extend E (fun _ => cutoff_zero E.R_ge)

theorem smooth : ContMDiff S R ∞ (ζ E) :=
  smooth_extend E (cutoff_smooth _) (fun _ => cutoff_zero E.R_ge)

theorem weight_smooth : ContMDiff S R ∞ (w E) := by
  refine contMDiff_const.add (smooth_extend E ((cutoff_smooth _).mul
    (Weighted.weight_smooth.sub contDiff_const)) (fun x hx => ?_))
  rw [cutoff_zero E.R_ge hx,zero_mul]

end Exterior
end Curvature.Graph.AEAtlas
