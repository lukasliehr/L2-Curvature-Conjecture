import Curvature.Optical.Massive.Besov.Bulk
import Curvature.Optical.Massive.Besov.Diagonal

/-!
# Extended Fourier estimate in bulk L²

Use the zero convention only for inadmissible input slices.
Each class has a joint Borel representative. Applying a fixed
block commutes with the inclusion into the ambient list, and
the sum of dyadic time norms may be infinite.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Besov

open Sharp (X Cutoff project)
open Sobolev (L2Class Gradient)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice)
attribute [local instance] InnerProductSpace.complexToReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [FiniteDimensional ℂ F] {C K s : ℝ}
    {A : Time s → L2Class 2 E →L[ℂ] L2Class 2 F}
    (χ : Cutoff) (hA : Strong A C) (hK : 0 ≤ K) (hH : ∀ t, Half (A t) K)

/-- One constant for both conclusions, also when the input bound
and the half-order bound on the family differ. -/
def total (C K : ℝ) := max C (cost K)

theorem total_ge : C ≤ total C K := le_max_left _ _

include hA hK hH

theorem included {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (J : E →ₗᵢ[ℝ] V) (J' : F →ₗᵢ[ℝ] Z)
    {f : Time s × X → E} (hf : MemLp f 2 ((intervalMeasure s).prod volume)) :
    Xq χ .two (J' ∘ op hA (hf.toLp f)) ≤ ENNReal.ofReal (total C K) * Xq χ .two (J ∘ f) := by
  have hu := mem_admissible hf
  rw [Xq_include χ J' (op_rep hA hf),Xq_include χ J hu]
  exact (family χ hK hH hu.stronglyMeasurable).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

theorem estimate (u : Bulk s E) :
    ‖op hA u‖ ≤ total C K * ‖u‖ ∧
    Xq χ .two (op hA u) ≤ ENNReal.ofReal (total C K) * Xq χ .two u := by
  refine ⟨(op_bound hA u).trans (mul_le_mul_of_nonneg_right total_ge (norm_nonneg _)),?_⟩
  have hu := mem_admissible (Lp.memLp u)
  have hv := mem_admissible (Lp.memLp (op hA u))
  have he : Admissible .two (op hA u) (fun t => A t (slice volume u t)) := by
    refine ⟨hv.joint,fun _ => ?_,by simp⟩
    filter_upwards [hv.two rfl,op_ae hA u] with t ht ht'
    rw [ht'] at ht
    exact ht
  rw [Xq_complex χ he,Xq_complex χ hu]
  exact (family χ hK hH hu.stronglyMeasurable).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

theorem bulk (u : Bulk s E) :
    ∃! v : Bulk s F, (slice volume v =ᵐ[intervalMeasure s] fun t => A t (slice volume u t)) ∧
      StronglyMeasurable (slice volume u) ∧ StronglyMeasurable (slice volume v) ∧
      (∀ j, StronglyMeasurable (fun t => project χ j (slice volume u t)) ∧
        StronglyMeasurable (fun t => project χ j (slice volume v t))) ∧
      ‖v‖ ≤ total C K * ‖u‖ ∧
      Xq χ .two v ≤ ENNReal.ofReal (total C K) * Xq χ .two u := by
  have hu := measurable χ u
  have hv := measurable χ (op hA u)
  exact ⟨op hA u,⟨op_ae hA u,hu.1,hv.1,fun j => ⟨hu.2 j,hv.2 j⟩,
    estimate χ hA hK hH u⟩,fun v h => (op_iff hA u v).mpr h.1⟩

end Curvature.Optical.Massive.Besov
