import Curvature.Optical.Massive.Lists.Sums

/-!
# Real Sobolev lists in a finite sum of arbitrary dimensions

Split and recombine the actual Fourier classes using the extended
norm identity. Each component has its original physical value and
the sum of the squared norms is exact, also for the empty family.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Sums
open Sobolev (L2Class Hs Complexified embedL2)
open Sharp.Euclidean (realSize realSize_physical)

variable {s : ℝ} {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]

theorem size_finite_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hs : 0 ≤ s) (x : L2Class 2 E) :
    realSize s x < ⊤ ↔ x ∈ Set.range (Hs.realPhysical hs) := by
  rw [Sharp.Interpolation.mem_real_iff,Hs.mem_range_physical_iff]
  exact ⟨fun h => ⟨Sobolev.weighted_measurable s (Lp.memLp _).1,h⟩,fun h => h.2⟩

theorem order_iff (hs : 0 ≤ s) (x : L2Class 2 (PiLp 2 V)) :
    x ∈ Set.range (Hs.realPhysical hs) ↔
      ∀ i, part i x ∈ Set.range (Hs.realPhysical hs) := by
  have he (z : ℝ≥0∞) : z < ⊤ ↔ z ^ 2 < ⊤ := by simp
  rw [← size_finite_iff,he,sobolev_sq,ENNReal.sum_lt_top]
  simp only [Finset.mem_univ,forall_const,← he,← size_finite_iff hs]

theorem order_sq (hs : 0 ≤ s) (u : Hs.realSpace s 2 (PiLp 2 V))
    (v : ∀ i, Hs.realSpace s 2 (V i))
    (he : ∀ i, Hs.realPhysical hs (v i) = part i (Hs.realPhysical hs u)) :
    ‖u‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h := sobolev_sq s (Hs.realPhysical hs u)
  simp_rw [← he,realSize_physical] at h
  have hh := congrArg ENNReal.toReal h
  have hf (i : ι) (_ : i ∈ Finset.univ) : ‖v i‖ₑ ^ 2 ≠ ⊤ := by finiteness
  rw [ENNReal.toReal_sum hf] at hh
  simpa only [ENNReal.toReal_pow,toReal_enorm] using hh

theorem split_order (hs : 0 ≤ s) (u : Hs.realSpace s 2 (PiLp 2 V)) :
    ∃ v : ∀ i, Hs.realSpace s 2 (V i),
      (∀ i, Hs.realPhysical hs (v i) = part i (Hs.realPhysical hs u)) ∧
      ‖u‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  choose v he using (order_iff hs (Hs.realPhysical hs u)).mp ⟨u,rfl⟩
  exact ⟨v,he,order_sq hs u v he⟩

theorem merge_order (hs : 0 ≤ s) (x : L2Class 2 (PiLp 2 V))
    (v : ∀ i, Hs.realSpace s 2 (V i)) (he : ∀ i, Hs.realPhysical hs (v i) = part i x) :
    ∃ u : Hs.realSpace s 2 (PiLp 2 V),
      Hs.realPhysical hs u = x ∧ ‖u‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨u,rfl⟩ := (order_iff hs x).mpr fun i => ⟨v i,he i⟩
  exact ⟨u,rfl,order_sq hs u v he⟩

end Curvature.Optical.Massive.Sums
