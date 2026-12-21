import Curvature.Hilbert.EndCutoffs.Profile

/-!
# Pasting radial functions on the ends

The open complement of finitely many closed tails provides the
neighbourhood of every point outside the end charts. This includes
the case of an empty family.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- The cutoff depends on the end charts alone, independently of
the Riemannian metric used for its estimates. -/
def endFunction {M : Type*} [TopologicalSpace M] {n : ℕ}
    (c : Fin n → OpenPartialHomeomorph M X) (χ : ℝ → ℝ) (R : ℝ) (p : M) : ℝ := by
  classical
  exact if h : ∃ i, p ∈ (c i).source then Einstein.Weights.radial χ R (c h.choose p) else 1

namespace ControlledEnds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n : ℕ} {R₀ Λ R : ℝ} (A : ControlledEnds hg n R₀ Λ)
    {χ : ℝ → ℝ}

def cutoff (χ : ℝ → ℝ) (R : ℝ) := endFunction A.chart χ R

theorem on_end (χ : ℝ → ℝ) (R : ℝ) (i : Fin n) {p : M} (hp : p ∈ (A.chart i).source) :
    A.cutoff χ R p = χ (‖A.chart i p‖/R) := by
  have he : ∃ i, p ∈ (A.chart i).source := ⟨i,hp⟩
  have hi : he.choose = i :=
    by_contra fun h => Set.disjoint_left.mp (A.disjoint h) he.choose_spec hp
  rw [cutoff,endFunction,dif_pos he,hi]
  rfl

theorem off_ends (χ : ℝ → ℝ) (R : ℝ) {p : M} (hp : ¬∃ i, p ∈ (A.chart i).source) :
    A.cutoff χ R p = 1 := by rw [cutoff,endFunction,dif_neg hp]

theorem one_near (h : EndProfile χ) (hR : 2*R₀ ≤ R) {p : M}
    (hp : ¬∃ i, p ∈ (A.chart i).source) :
    A.cutoff χ R =ᶠ[𝓝 p] fun _ => 1 := by
  have ho : IsOpen (⋃ i, closedTail (A.chart i) R)ᶜ :=
    (isClosed_iUnion_of_finite fun i => A.closed i R hR).isOpen_compl
  have hm : p ∈ (⋃ i, closedTail (A.chart i) R)ᶜ := by
    intro hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact hp ⟨i,hi.1⟩
  filter_upwards [ho.eventually_mem hm] with x hx
  by_cases hu : ∃ i, x ∈ (A.chart i).source
  · obtain ⟨i,hi⟩ := hu
    have hl : ‖A.chart i x‖ < R :=
      lt_of_not_ge fun hn => hx (mem_iUnion.mpr ⟨i,hi,hn⟩)
    rw [A.on_end χ R i hi]
    exact h.one _ ((div_le_one (by linarith [A.radius])).mpr hl.le)
  exact A.off_ends χ R hu

theorem cutoff_smooth (h : EndProfile χ) (hR : 2*R₀ ≤ R) :
    ContMDiff I ℝ₀ ∞ (A.cutoff χ R) := by
  intro p
  by_cases hu : ∃ i, p ∈ (A.chart i).source
  · obtain ⟨i,hi⟩ := hu
    have hz := (A.mem_target i).mp ((A.chart i).map_source hi)
    have hr := h.radial_smooth R (norm_pos_iff.mp
      ((zero_lt_one.trans_le A.radius).trans hz))
    refine (hr.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas (A.atlas i) hi)).congr_of_eventuallyEq ?_
    exact ((A.chart i).open_source.eventually_mem hi).mono fun _ hx => A.on_end χ R i hx
  exact contMDiffAt_const.congr_of_eventuallyEq (A.one_near h hR hu)

theorem cutoff_range (h : EndProfile χ) (R : ℝ) (p : M) :
    A.cutoff χ R p ∈ Icc (0:ℝ) 1 := by
  by_cases hu : ∃ i, p ∈ (A.chart i).source
  · obtain ⟨i,hi⟩ := hu
    rw [A.on_end χ R i hi]
    exact h.range _
  rw [A.off_ends χ R hu]
  exact right_mem_Icc.mpr zero_le_one

theorem cutoff_compact (h : EndProfile χ) (hR : 2*R₀ ≤ R) :
    HasCompactSupport (A.cutoff χ R) := by
  have hr : 0 < R := by linarith [A.radius]
  refine HasCompactSupport.intro (A.compact (2*R) (by linarith)) fun x hx => ?_
  obtain ⟨i,hi,ht⟩ := mem_iUnion.mp (notMem_compl_iff.mp hx)
  rw [A.on_end χ R i hi]
  exact h.zero _ ((le_div_iff₀ hr).mpr (le_of_lt ht))

theorem cutoff_eventually (h : EndProfile χ) (p : M) :
    ∀ᶠ R : ℝ in atTop, A.cutoff χ R p = 1 := by
  by_cases hu : ∃ i, p ∈ (A.chart i).source
  · obtain ⟨i,hi⟩ := hu
    filter_upwards [eventually_ge_atTop ‖A.chart i p‖,eventually_gt_atTop 0] with R hR hr
    rw [A.on_end χ R i hi]
    exact h.one _ ((div_le_one hr).mpr hR)
  exact Eventually.of_forall fun R => A.off_ends χ R hu

end ControlledEnds
end Curvature.Hilbert
