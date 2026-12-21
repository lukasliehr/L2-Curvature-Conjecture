import Curvature.Green.Capacity.EndTrace.Euclidean
import Curvature.Green.ProperComparison
import Curvature.Hilbert.ManifoldEnergy.Tests

/-!
# Annular and Hardy estimates with free inner trace

Part 3, Lemma `st:green:end-trace`. The intersection of the support
with the actual closed tail is compact even when the tail is
noncompact. The resulting outer radius works for both estimates
and requires no restriction at the inner sphere.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.AEEnds

open Harmonic (X volumeMeasure)
open Weighted (exterior)
open Sobolev (classicalGradient)
open Hilbert.ManifoldEnergy (tests smooth)
open Capacity (annulus shell)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {N : ℕ} {R₀ Λ a b : ℝ} (A : AEEnds hg N R₀ Λ) (i : Fin N)

theorem tail_vanish (u : tests M) (ha : R₀ < a) (b : ℝ) :
    ∃ T : ℝ, b ≤ T ∧ ∀ x : X, T ≤ ‖x‖ → u.val ∘ (A.chart i).symm =ᶠ[𝓝 x] 0 := by
  let χ := A.chart i
  have hk : IsCompact (tsupport u.val ∩ closedTail χ a) :=
    (show IsCompact (tsupport u.val) from Hilbert.ManifoldEnergy.compact u).inter_right (A.closed_tail hg i ha).1
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (χ.continuousOn.mono (fun _ hx => hx.2.1))
  refine ⟨max b (max C a + 1),le_max_left _ _,fun x hx => ?_⟩
  have h : max C a < ‖x‖ := (lt_add_one _).trans_le ((le_max_right _ _).trans hx)
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  have ht := (le_max_right C a).trans_lt hy
  have hm := (A.mem_target i).mpr (ha.trans ht)
  by_contra hn
  have ha' : χ.symm y ∈ closedTail χ a :=
    ⟨χ.map_target hm,by rw [χ.right_inv hm]; exact ht.le⟩
  have hd := hC _ ⟨subset_tsupport u.val hn,ha'⟩
  rw [χ.right_inv hm] at hd
  exact hy.not_ge (hd.trans (le_max_left _ _))

theorem chart_smooth (u : tests M) :
    ContDiffOn ℝ 1 (u.val ∘ (A.chart i).symm) (A.chart i).target :=
  (contMDiffOn_iff_contDiffOn.mp ((smooth u).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (A.atlas i)))).of_le (by simp)

theorem shell_sub (ha : R₀ < a) : shell a b ⊆ (A.chart i).target :=
  fun _ hx => (A.mem_target i).mpr (ha.trans_le hx.1)

theorem end_trace (u : tests M) (ha : R₀ < a) (hb : a < b) :
    let U := u.val ∘ (A.chart i).symm
    IntegrableOn (fun x => |U x|^2 / ‖x‖^2) (exterior a) ∧
    IntegrableOn (fun x => ‖classicalGradient U x‖^2) (exterior a) ∧
    (∫ x in exterior a, |U x|^2 / ‖x‖^2) ≤ 4 * (∫ x in exterior a, ‖classicalGradient U x‖^2) ∧
    (∫ x in annulus a b, |U x|^2) ≤
      ((b^2-a^2)/2) * ∫ x in exterior a, ‖classicalGradient U x‖^2 := by
  intro U
  obtain ⟨T,hT,hz⟩ := A.tail_vanish i u ha b
  exact Capacity.EndTrace.bounds (A.radius.trans ha) hb hT (A.chart i).open_target
    (A.shell_sub i ha) (A.chart_smooth i u) hz

end Curvature.Green.AEEnds
