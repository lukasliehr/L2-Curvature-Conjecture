import Curvature.Green.Capacity.Chain.Geometry

/-!
# Chain constants and positive overlaps

For `st:green:chain-poincare`, an edge has positive measure
precisely when the open overlap is nonempty. The minimum uses
all distinct intersecting pairs. The empty edge set has the
designated constant one.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

theorem const_two {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {E : Set Y} (h : μ E < ⊤) (c : ℝ) :
    eLpNorm (fun _ => c) 2 (μ.restrict E) = ENNReal.ofReal (|c| * √(μ.real E)) := by
  rw [eLpNorm_const' _ (by norm_num) (by simp),Measure.restrict_apply_univ,ENNReal.toReal_ofNat,
    Real.enorm_eq_ofReal_abs,ENNReal.ofReal_mul (abs_nonneg _),Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num),
    measureReal_def,ENNReal.ofReal_toReal h.ne]

theorem finite_union_two {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {ι : Type*} [Fintype ι] (A : ι → Set Y) (f : Y → ℝ) :
    eLpNorm f 2 (μ.restrict (⋃ i, A i)) ≤ ∑ i, eLpNorm f 2 (μ.restrict (A i)) := by
  have he (S : Set Y) : eLpNorm f 2 (μ.restrict S) ^ 2 = ∫⁻ x in S, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ.restrict S) (p := 2) two_ne_zero
  have h := lintegral_iUnion_le (μ := μ) A (fun x => ‖f x‖ₑ ^ 2)
  rw [tsum_fintype] at h
  simp_rw [← he] at h
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  exact h.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le)

namespace Chain
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {ι : Type*} [Fintype ι] (P : Chain g ι)
    (hg : IsRiemannian I g)

def largest : ℝ := Finset.univ.sup' ⟨P.first,Finset.mem_univ _⟩ (fun i => (P.patch i).cost)

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem cost_le (i : ι) : (P.patch i).cost ≤ P.largest :=
  Finset.le_sup' (fun k => (P.patch k).cost) (Finset.mem_univ i)

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem largest_pos : 0 < P.largest := (P.patch P.first).cost_pos.trans_le (P.cost_le _)

open Classical in
def edges : Finset (ι × ι) :=
  Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧ ((P.patch ij.1).region ∩ (P.patch ij.2).region).Nonempty

def overlap (ij : ι × ι) :=
  (volumeMeasure hg).real ((P.patch ij.1).region ∩ (P.patch ij.2).region)

open Classical in
def ε : ℝ := if h : P.edges.Nonempty then P.edges.inf' h (P.overlap hg) else 1

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem mem_edges {i j : ι} : (i,j) ∈ P.edges ↔
    i ≠ j ∧ ((P.patch i).region ∩ (P.patch j).region).Nonempty := by
  classical
  simp [edges]

omit [Fintype ι] in
theorem overlap_finite (i j : ι) :
    volumeMeasure hg ((P.patch i).region ∩ (P.patch j).region) < ⊤ :=
  (measure_mono inter_subset_left).trans_lt ((P.patch i).finite hg)

omit [Fintype ι] in
theorem overlap_pos {i j : ι} (h : ((P.patch i).region ∩ (P.patch j).region).Nonempty) :
    0 < P.overlap hg (i,j) :=
  ENNReal.toReal_pos ((volume_properties hg).2.2.2.1 _
    ((P.patch i).isOpen.inter (P.patch j).isOpen) h).ne' (P.overlap_finite hg i j).ne

theorem ε_le {i j : ι} (hn : i ≠ j) (h : ((P.patch i).region ∩ (P.patch j).region).Nonempty) :
    P.ε hg ≤ P.overlap hg (i,j) := by
  have hm := P.mem_edges.mpr ⟨hn,h⟩
  rw [ε,dif_pos (show P.edges.Nonempty from ⟨_,hm⟩)]
  exact Finset.inf'_le _ hm

theorem ε_pos : 0 < P.ε hg := by
  rw [ε]
  split
  · exact (Finset.lt_inf'_iff _).mpr fun ⟨i,j⟩ h => P.overlap_pos hg (P.mem_edges.mp h).2
  · exact one_pos

theorem ε_single (h : Fintype.card ι = 1) : P.ε hg = 1 := by
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp h
  have he : ¬P.edges.Nonempty := by
    rintro ⟨⟨i,j⟩,hij⟩
    exact (P.mem_edges.mp hij).1 ((ha i).trans (ha j).symm)
  rw [ε,dif_neg he]

def drift : ℝ := 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * P.largest / √(P.ε hg)

def cost : ℝ :=
  ∑ i, ((P.patch i).cost + P.drift hg * √((volumeMeasure hg).real (P.patch i).region))

theorem drift_nonneg : 0 ≤ P.drift hg := by
  have hp := P.largest_pos
  unfold drift
  positivity

theorem cost_nonneg : 0 ≤ P.cost hg :=
  Finset.sum_nonneg fun i _ =>
    add_nonneg (P.patch i).cost_pos.le (mul_nonneg (P.drift_nonneg hg) (Real.sqrt_nonneg _))

end Chain
end Curvature.Green.Capacity
