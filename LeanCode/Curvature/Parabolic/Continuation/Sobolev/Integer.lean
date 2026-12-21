import Curvature.Parabolic.Continuation.Norms
import Curvature.Parabolic.Sobolev.Integer

/-!
# Smooth spatial representatives and real Fourier classes

Lemma 21.6(a) (`st:paracont-b:sobolev-identification`). The order-zero term supplies the actual L²
representative. Uniqueness of weak derivatives identifies each
Fourier partial with its ordinary counterpart on the whole plane.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane)
open Sobolev (L2Class Hs MultiIndex)

open FourierTransform
open Sobolev (indices HasL2Partials HasWeakPartial Complexified embedL2 multiSymbol)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {j : ℕ} {f : Plane → E} {u : Hs.realSpace (j:ℝ) 2 E} {α : MultiIndex 2}

def Represents (j : ℕ) (f : Plane → E) (u : Hs.realSpace (j:ℝ) 2 E) : Prop :=
  ⇑(Hs.realPhysical (Nat.cast_nonneg j) u) =ᵐ[volume] f

theorem Represents.unique {v : Hs.realSpace (j:ℝ) 2 E} (hu : Represents j f u)
    (hv : Represents j f v) : u = v :=
  Hs.realPhysical_injective (Nat.cast_nonneg j) (Lp.ext (EventuallyEq.trans hu (EventuallyEq.symm hv)))

omit [FiniteDimensional ℝ E] in
theorem spatial_weak (hf : ContDiff ℝ ∞ f) (hα : α ∈ indices 2 j) :
    HasWeakPartial ⊤ α f (spatialPartial α f) :=
  (Sobolev.classical_weak (U := ⊤)
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffOn
      α (Sobolev.mem_indices.mp hα)).1

theorem represents_of_finite (hf : ContDiff ℝ ∞ f) (hn : integerNorm j f < ⊤) :
    ∃! u, Represents j f u := by
  let v := physicalClass hf hn
  have hh : HasL2Partials j v := by
    intro α hα
    let h := integerNorm_memLp hf hn hα
    exact ⟨h.toLp _,(spatial_weak hf hα).congr
      (ae_restrict_of_ae (physicalClass_ae hf hn).symm)
      (ae_restrict_of_ae h.coeFn_toLp.symm)⟩
  obtain ⟨u,hu⟩ := (Hs.mem_real_integer_iff j v).mpr hh
  have he : Represents j f u := by
    rw [Represents,hu]
    exact physicalClass_ae hf hn
  exact ⟨u,he,fun _ hv => hv.unique he⟩

theorem Represents.partial_ae (hu : Represents j f u) (hf : ContDiff ℝ ∞ f)
    (hα : α ∈ indices 2 j) :
    ⇑(realIntegerPartial j u α) =ᵐ[volume] spatialPartial α f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := (realIntegerPartial_weak j u α hα).congr (ae_restrict_of_ae hu) EventuallyEq.rfl
  have he := h.unique (spatial_weak hf hα)
  simpa only [Opens.coe_top,Measure.restrict_univ] using he

theorem partial_multiplier (u : Hs.realSpace (j:ℝ) 2 E) (hα : α ∈ indices 2 j) :
    (𝓕 (embedL2 (realIntegerPartial j u α)) : L2Class 2 (Complexified E)) =ᵐ[volume]
      (fun ξ => multiSymbol α ξ •
        (𝓕 (embedL2 (Hs.realPhysical (Nat.cast_nonneg j) u)) : L2Class 2 (Complexified E)) ξ) :=
  (Sobolev.real_weakPartial_fourier α _ _).mp (realIntegerPartial_weak j u α hα)

theorem Represents.finite (hu : Represents j f u) (hf : ContDiff ℝ ∞ f) :
    integerNorm j f < ⊤ := by
  refine (integerNorm_finite_iff _ _).mpr fun α hα => ?_
  rw [← eLpNorm_congr_ae (hu.partial_ae hf hα)]
  exact (Lp.memLp _).2

theorem identification (hf : ContDiff ℝ ∞ f) :
    integerNorm j f < ⊤ ↔ ∃! u, Represents j f u :=
  ⟨represents_of_finite hf,fun ⟨_,hu,_⟩ => hu.finite hf⟩

theorem Represents.value_eq (hu : Represents j f u) (hf : ContDiff ℝ ∞ f) :
    value j f = realIntegerSize j u := by
  apply (sq_eq_sq₀ (value_nonneg _ _) (Real.sqrt_nonneg _)).mp
  rw [value_sq hf (hu.finite hf),Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← eLpNorm_congr_ae (hu.partial_ae hf hα),Lp.norm_def]

theorem Represents.bounds (hu : Represents j f u) (hf : ContDiff ℝ ∞ f) :
    value j f ≤ ‖u‖ ∧ ‖u‖ ≤ (3:ℝ)^((j:ℝ)/2) * value j f := by
  have hh := Hs.real_integer_norm_bounds (realIntegerPartial_weak j u)
  rw [hu.value_eq hf]
  have hv : 0 ≤ realIntegerSize j u := Real.sqrt_nonneg _
  have hs : realIntegerSize j u ^ 2 = ∑ α ∈ indices 2 j, ‖realIntegerPartial j u α‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨le_of_sq_le_sq (hs.trans_le hh.1) (norm_nonneg _), le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,hs,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
    Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
  simpa only [Nat.cast_ofNat,show (2:ℝ)+1 = 3 by norm_num] using hh.2

end Curvature.Parabolic.Continuation
