import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.ClassicalLapse.Family.Spaces
import Curvature.WaveAtlas.Spatial.Translation
import Curvature.Sobolev.SmoothWeak
import Curvature.Measure.Dilation

/-!
# The original Sobolev sums under the end dilation

The array may have any finite-dimensional target. The weak
partials coincide almost everywhere with the ordinary derivatives
on the two open domains. The change of measure is exact.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix)
open Extension.Classical (entries MemW MatArray)
open Green (Comparison)
open Sobolev (classicalGradient directional axis)
open Weighted (exterior Region vol derivative JetIndex)
local notation "I" => 𝓘(ℝ,X)
variable {D : MaximalData}
namespace InitialCharts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f u : X → E} {r c : ℝ} {U V : Region}

theorem scaled_step (hf : ContDiffOn ℝ ∞ f V)
    (h : MapsTo (fun x : X => r • x) U V)
    (he : ∀ x ∈ U, u x = c • f (r • x)) {x : X} (hx : x ∈ U) (v : X) :
    fderiv ℝ u x v = (c*r) • fderiv ℝ f (r • x) v := by
  have hd := ((hf.contDiffAt (V.isOpen.mem_nhds (h hx))).differentiableAt
    (by simp)).hasFDerivAt
  have hg : u =ᶠ[𝓝 x] fun y => c • f (r • y) := eventually_of_mem (U.isOpen.mem_nhds hx) he
  rw [hg.fderiv_eq]
  change fderiv ℝ (c • (f ∘ fun y => r • y)) x v = _
  rw [((hd.comp x (r • ContinuousLinearMap.id ℝ X).hasFDerivAt).const_smul c).fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,mul_smul]

theorem scaled_gradient (hf : ContDiffOn ℝ ∞ f V)
    (h : MapsTo (fun x : X => r • x) U V)
    (he : ∀ x ∈ U, u x = c • f (r • x)) {x : X} (hx : x ∈ U) :
    classicalGradient u x = (c*r) • classicalGradient f (r • x) :=
  PiLp.ext fun i => scaled_step hf h he hx (axis i)

theorem smooth_directions (hf : ContDiffOn ℝ ∞ f V) (l : List X) :
    ContDiffOn ℝ ∞ (directional l f) V := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    rw [directional]
    exact (ih.fderiv_of_isOpen V.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
      contDiffOn_const

theorem scaled_directions (hf : ContDiffOn ℝ ∞ f V)
    (h : MapsTo (fun x : X => r • x) U V)
    (he : ∀ x ∈ U, u x = c • f (r • x)) (l : List X) :
    ∀ x ∈ U, directional l u x = (c*r^l.length) • directional l f (r • x) := by
  induction l with
  | nil => simpa [directional] using he
  | cons v l ih =>
    intro x hx
    rw [directional,directional,List.length_cons,pow_succ,← mul_assoc]
    exact scaled_step (smooth_directions hf l) h ih hx v

variable [FiniteDimensional ℝ E]

theorem mem_of_smooth {q : ℕ} (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ β : JetIndex q, MemLp (directional (Sobolev.coordinateDirections β.val) f) 2 (vol U)) :
    MemW U q 2 f := by
  letI := FiniteDimensional.complete ℝ E
  have hs := Weighted.classical_localSobolev
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))
  refine ⟨by norm_num,fun β => hs.partial (Weighted.mem_indices.mp β.property),
    ENNReal.sum_lt_top.mpr fun β _ => ?_⟩
  rw [eLpNorm_congr_ae (WaveAtlas.Spatial.derivative_formula hf β.val)]
  exact (h β).2

theorem core_mem (hf : ContDiffOn ℝ ∞ f (ball 0 2)) (q : ℕ) :
    MemW (Weighted.ball 1) q 2 f := by
  letI := FiniteDimensional.complete ℝ E
  have hs : (Weighted.ball 2 : Set X) = ball 0 2 := by
    ext x; change ‖x‖ < 2 ↔ _; rw [mem_ball,dist_zero_right]
  have hs' : (Weighted.ball 1 : Set X) = ball 0 1 := by
    ext x; change ‖x‖ < 1 ↔ _; rw [mem_ball,dist_zero_right]
  have hh : ContDiffOn ℝ ∞ f (Weighted.ball 2) := hs.symm ▸ hf
  have hk : IsCompact (closure (Weighted.ball 1 : Set X)) := by
    rw [hs',closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
  have hu : closure (Weighted.ball 1 : Set X) ⊆ (Weighted.ball 2 : Set X) := by
    rw [hs',hs,closure_ball _ one_ne_zero]
    exact closedBall_subset_ball (by norm_num)
  exact mem_of_smooth (hh.mono (subset_closure.trans hu)) (fun β =>
    (Sobolev.smooth_weak_local
      (hh.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)) 2 (Weighted.ball 1)
      hk hu β.val β.property).2)

theorem scaled_mem (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f V)
    (h : MapsTo (fun x : X => r • x) U V)
    (he : ∀ x ∈ U, u x = c • f (r • x)) {q : ℕ} (hW : MemW V q 2 f) :
    MemW U q 2 u := by
  have hu : ContDiffOn ℝ ∞ u U :=
    ((hf.comp (contDiffOn_id.const_smul _) h).const_smul c).congr he
  apply mem_of_smooth hu
  intro β
  let F := directional (Sobolev.coordinateDirections β.val) f
  have hm : MemLp F 2 (vol V) :=
    (chartH.slot hW β).ae_eq (WaveAtlas.Spatial.derivative_formula hf β.val)
  have hc : MemLp F 2 ((vol U).map (fun x => r • x)) := by
    have hh := dilation_map_restrict volume (0 : X) hr (U : Set X)
    simp only [zero_add] at hh
    rw [vol,hh]
    exact (hm.mono_measure (Measure.restrict_mono_set _ h.image_subset)).smul_measure
      ENNReal.ofReal_ne_top
  exact ((hc.comp_of_map (by fun_prop)).const_smul
    (c * r^(Sobolev.coordinateDirections β.val).length)).ae_eq
      ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx =>
        (scaled_directions hf h he _ x hx).symm)

end InitialCharts
end Curvature.ClassicalLapse
