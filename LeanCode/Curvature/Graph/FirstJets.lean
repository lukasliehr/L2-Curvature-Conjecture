import Curvature.Graph.FirstJets.Pointwise
import Curvature.Graph.FirstJets.Differential

/-!
# Compact range of the first graph jets

The first-jet part of `st:fd030-3:coefficients`. The construction
covers every extended label patch and both faces of the closed
strip. The time tangent fixes the future sign of the normal.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {A : Type*} {B : ℕ → ℝ} {P₀ : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P₀) (α : A) (i : Strip.Index Z) {t : ℝ} {x : X} {p : Slope}

theorem slope_range (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (hp : ‖p‖ ≤ slope Z.c.C Z.c.a) :
    let n := ν O α i (t,x)
    let H := baseMetric O α i (t,x)
    n * √(p (H.inverse p)) ≤ 1/2 ∧
    3/4 * (n^2)⁻¹ ≤ (n^2)⁻¹ - p (H.inverse p) ∧
    ∀ v, 3/4 * H v v ≤ graphForm H n p v v := by
  let b := product_bounds O α i ht hx
  exact ⟨b.dual hp,b.gap hp,fun v => (b.form_bounds hp v).1⟩

theorem denom_bound (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (hp : ‖p‖ ≤ slope Z.c.C Z.c.a) :
    (ν O α i (t,x)) ^ 2 ≤ denom (entry O α i (t,x) p) := by
  have hh := (projected_square (metric_on O α i) (Strip.path_mem O α i ht x)
    (induced_pos O α i ht hx hp)).2
  rw [projected_eq O α i (Strip.time_flow Z ht),time_square O α i ht hx] at hh
  exact le_neg.mpr hh

theorem entry_mem (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (hp : ‖p‖ ≤ slope Z.c.C Z.c.a) :
    entry O α i (t,x) p ∈ compactSet Z.c.C Z.c.a := by
  refine ⟨⟨⟨matrix_mem O α i (Strip.time_flow Z ht) x,⟨mem_closedBall_zero_iff.mpr
    (P_bound O α i ht x),?_⟩,mem_closedBall_zero_iff.mpr hp⟩,
    fun v => (gram_bounds O α i ht hx hp v).1⟩,?_⟩
  · intro v
    have hh := (P O α i (t,x)).inverse.le_of_opNorm_le (P_inv_bound O α i ht x)
      (P O α i (t,x) v)
    rwa [(P_invertible O α i ht x).inverse_apply_self] at hh
  · exact (pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans Z.c.C_ge))
      (product_bounds O α i ht hx).lapse.1 2).trans (denom_bound O α i ht hx hp)

theorem entry_good (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (hp : ‖p‖ ≤ slope Z.c.C Z.c.a) : entry O α i (t,x) p ∈ good :=
  compactSet_good Z.c.C_ge _ (entry_mem O α i ht hx hp)

theorem future_normal (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i)
    (hp : ‖p‖ ≤ slope Z.c.C Z.c.a) :
    let c := entry O α i (t,x) p
    form c.1.val (N c) (N c) = -1 ∧ form c.1.val (N c) (V c.1) < 0 ∧
      ∀ j, form c.1.val (N c) (E c j) = 0 := by
  have hg := metric_on O α i
  have hy := Strip.path_mem O α i ht x
  have hm := induced_pos O α i ht hx hp
  have hT := time_negative O α i ht hx
  have hu := Graph.normal_unit hg hy hT hm
  have hf := Graph.normal_future hg hy hT hm
  have ho := Graph.normal_orthogonal hg hy hm
  simp only [normal_eq O α i (Strip.time_flow Z ht),timeVector_eq O α i (Strip.time_flow Z ht),
    tangent_eq O α i (Strip.time_flow Z ht)] at hu hf ho
  exact ⟨hu,hf,ho⟩

theorem uniform_bounds {C : ℝ} (hC : 1 ≤ C) (a : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c ∈ compactSet C a, ‖c.1‖ ≤ B ∧ ‖c.1.val⁻¹‖ ≤ B ∧
      ‖c.2.1‖ ≤ B ∧ ‖c.2.1.inverse‖ ≤ B ∧ ‖(gram c)⁻¹‖ ≤ B ∧ ‖N c‖ ≤ B := by
  have hk := isCompact_compactSet hC a
  have hs := compactSet_good hC a
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((P_inverse_smooth.continuousOn.prodMk
      (inverse_smooth.continuousOn.prodMk N_smooth.continuousOn)).mono hs)
  refine ⟨max C B,hC.trans (le_max_left _ _),fun c hc => ?_⟩
  have hh := hB c hc
  simp only [Prod.norm_def,max_le_iff] at hh
  exact ⟨hc.1.1.1.2.1.trans (le_max_left _ _),hc.1.1.1.2.2.1.trans (le_max_left _ _),
    (mem_closedBall_zero_iff.mp hc.1.1.2.1.1).trans (le_max_left _ _),
    hh.1.trans (le_max_right _ _),hh.2.1.trans (le_max_right _ _),hh.2.2.trans (le_max_right _ _)⟩

end Curvature.Graph.FirstJets
