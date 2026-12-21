import Curvature.Registration.BoostImprovement.Physical

/-!
# The time and space directions of the graph

For `st:fd034-2:boost-improvement`, decompose the vertical velocity
into its normal and spatial parts in the clock frame. The first
coefficient is the lapse, and timelikeness bounds the second by the
same lapse. The horizontal directions need only the upper metric bound.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

open scoped Real

namespace Boost.Frame

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {G : LinearMap.BilinForm ℝ V} {T : V} (b : Boost.Frame G T)
    {α : Dual ℝ V} {C n : ℝ} {w : V}

theorem vertical (ht : G w w ≤ 0) (hn : n ∈ Ioc 0 1) (hw : G w T = -n)
    (hT : |α T| ≤ C) (hα : b.length α ≤ C) : |α w| ≤ 2*C := by
  have hh : √(G (b.project w) (b.project w)) ≤ 1 := by
    rw [b.project_sq,hw]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [hn.1,hn.2]⟩
  have hx := (b.eval (b.project_normal w) α).trans
    ((mul_le_of_le_one_right (b.nonneg _) hh).trans hα)
  have hy : |n * α T| ≤ C := by
    rw [abs_mul,abs_of_pos hn.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hn.2).trans hT
  rw [show α w = α (b.project w) + n * α T by
    rw [project,map_add,map_smul,hw,smul_eq_mul]; ring,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem horizontal {L : ℝ} (hL : 0 ≤ L) (hw : G w T = 0)
    (hm : G w w ≤ L ^ 2) (hα : b.length α ≤ C) : |α w| ≤ L*C := by
  rw [mul_comm]
  exact (b.eval hw α).trans
    (mul_le_mul hα (Real.sqrt_le_iff.mpr ⟨hL,hm⟩) (Real.sqrt_nonneg _) ((b.nonneg _).trans hα))

end Boost.Frame

namespace MatchedData

variable {W : Set M} {Φ : M → M'} {s : J}

include d in
theorem regular_boost (hΦ : IsometryOn I I' g g' W Φ) {y : M} (hy : y ∈ W) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (Boost.value I I' g g' t τ Φ) y :=
  Boost.smoothAt d.physical.space.slab.metric.toSmoothMetric d.reference.metric.toSmoothMetric
    (d.physical.space.slab.dimension.trans d.reference.dimension.symm) d.smooth.1.clock
    d.reference.clock d.physical.space.slab.timelike d.reference.timelike hΦ hy

theorem boost_frame (hΦ : IsometryOn I I' g g' W Φ) (y : Leaf J t s)
    (hy : y.val ∈ W) (hν : Boost.value I I' g g' t τ Φ y.val ∈ Icc 0 (5/4)) :
    let α := mvfderiv I (Boost.value I I' g g' t τ Φ) y.val
    let C := 2 * (p.κ + p.M*p.η + d.sliceK s y + d.reference.q (Φ y.val))
    ∃ b : Boost.ClockFrame I g t y.val, |α (normal I g t y.val)| ≤ C ∧
      b.length α.toLinearMap ≤ C := by
  intro α C
  let L := d.physical.space.slab
  obtain ⟨b,_,_,hb⟩ := Boost.level_lengths L.metric L.dimension d.smooth.1.clock L.timelike
    ((L.smooth s).mdifferentiable (by simp) y) (fun q => q.property) (d.physical.slice_riemannian s)
  let r : J' := ⟨τ (Φ y.val),d.reference.onto ▸ mem_range_self _⟩
  let x : Leaf J' τ r := ⟨Φ y.val,rfl⟩
  obtain ⟨ht,hv⟩ := Boost.matched_derivatives d.physical d.reference d.smooth.1.clock hΦ y hy hν
  have h₀ := d.log_le s y
  have h₁ := d.reference_log_le r x
  have h₂ := d.sliceK_nonneg s y
  refine ⟨b,ht.trans ?_,?_⟩
  · unfold C
    linarith
  · unfold α
    erw [hb _ ((d.regular_boost hΦ hy).mdifferentiableAt (by simp))]
    refine hv.trans ?_
    unfold C sliceK
    linarith [p.kappa_nonneg]

include d in
theorem clock_pairing {y : M} (w : TangentSpace I y) :
    g y w (normal I g t y) = -(lapse I g t y * mvfderiv I t y w) := by
  rw [d.physical.space.slab.metric.symm,d.physical.clock_normal]
  have hn := d.physical.space.slab.lapse_pos y
  field_simp

end MatchedData
end Curvature.Registration
