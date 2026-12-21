import Curvature.Parabolic.Continuation.Setting
import Curvature.Parabolic.Fourier.Partial
import Curvature.Analysis.TimeDerivative

/-!
# Classes, norms and endpoint conventions

Definition 21.5 (`st:fm023-2:norms`). The finite real value of
an integer size is used only after its finiteness is known. Every
time derivative on a closed interval uses that interval, so this
formulation makes no choice of data beyond the ends.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Ambient Field Label strip slope)
open Sobolev (L2Class Hs MultiIndex axis)

open Sobolev (indices Gradient classicalGradient)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : Plane → E} {a b : ℝ} {J : Set ℝ}

theorem integerNorm_memLp (hf : ContDiff ℝ ∞ f) (hn : integerNorm m f < ⊤)
    {α : MultiIndex 2} (hα : α ∈ indices 2 m) :
    MemLp (spatialPartial α f) 2 volume := by
  refine ⟨?_,(integerNorm_finite_iff m f).mp hn α hα⟩
  rw [spatialPartial_eq]
  exact (contDiffOn_univ.mp
    (Mixed.smooth_derivs axis hf.contDiffOn isOpen_univ α)).continuous.aestronglyMeasurable

theorem memLp_of_finite (hf : ContDiff ℝ ∞ f) (hn : integerNorm m f < ⊤) :
    MemLp f 2 volume := by
  simpa only [spatialPartial_zero] using integerNorm_memLp hf hn (α := 0) (by simp)

def physicalClass (hf : ContDiff ℝ ∞ f) (hn : integerNorm m f < ⊤) : L2Class 2 E :=
  (memLp_of_finite hf hn).toLp _

theorem physicalClass_ae (hf : ContDiff ℝ ∞ f) (hn : integerNorm m f < ⊤) :
    ⇑(physicalClass hf hn) =ᵐ[volume] f := (memLp_of_finite hf hn).coeFn_toLp

def value (m : ℕ) (f : Plane → E) := (integerNorm m f).toReal

theorem value_nonneg (m : ℕ) (f : Plane → E) : 0 ≤ value m f := ENNReal.toReal_nonneg

theorem value_ofReal (hn : integerNorm m f < ⊤) :
    ENNReal.ofReal (value m f) = integerNorm m f := ENNReal.ofReal_toReal hn.ne

theorem value_sq (hf : ContDiff ℝ ∞ f) (hn : integerNorm m f < ⊤) :
    value m f ^ 2 = ∑ α ∈ indices 2 m, (eLpNorm (spatialPartial α f) 2 volume).toReal ^ 2 := by
  rw [value,← ENNReal.toReal_pow,integerNorm_sq,integerSq,
    ENNReal.toReal_sum (fun α hα => ENNReal.pow_ne_top (integerNorm_memLp hf hn hα).2.ne)]
  simp only [ENNReal.toReal_pow]

theorem gradientNorm_integral (m : ℕ) (f : Plane → E) :
    gradientNorm m f ^ 2 = ∑ i : Fin 2, ∑ α ∈ indices 2 m,
      ∫⁻ y, ‖spatialPartial α (fun x => classicalGradient f x i) y‖ₑ ^ 2 := by
  rw [gradientNorm_sq]
  exact Finset.sum_congr rfl fun _ _ => integerNorm_integral _ _

/-- All time orders, with derivatives at both attained ends. -/
theorem time_iff {p : ℝ → E} (hab : a < b) (l : ℕ) :
    ContDiffOn ℝ l p (Icc a b) ↔ ∃ z, Time.IsJet (Icc a b) l p z :=
  Time.contDiffOn_iff_jet (r := l) (uniqueDiffOn_Icc hab)

theorem Path.time_jets (p : Path J) (j : ℕ) (hab : a < b) (hJ : Icc a b ⊆ J) (l : ℕ) :
    ∃ z, Time.IsJet (Icc a b) l (p.order j) z :=
  (time_iff hab l).mp (p.compact j hab hJ l)

theorem Path.jet_continuous (p : Path J) (j : ℕ) (hab : a < b) (hJ : Icc a b ⊆ J)
    (l : ℕ) : ContinuousOn (iteratedDerivWithin l (p.order j) (Icc a b)) (Icc a b) :=
  (p.compact j hab hJ l).continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)

theorem Path.jet_derivative (p : Path J) (j : ℕ) (hab : a < b) (hJ : Icc a b ⊆ J)
    (l : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin l (p.order j) (Icc a b))
      (iteratedDerivWithin (l+1) (p.order j) (Icc a b) t) (Icc a b) t := by
  rw [iteratedDerivWithin_succ]
  have h := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hab)).mp
    (p.compact j hab hJ (l+1))
  exact (h.2 l (Nat.lt_succ_self _) t ht).hasDerivWithinAt

theorem Path.remainder_ae (p : Path J) (j : ℕ) {t : ℝ} (ht : t ∈ J) :
    (fun y => p.remainder (t,y)) =ᵐ[volume]
      (Hs.realPhysical (Nat.cast_nonneg j) (p.order j t) : L2Class 2 ℝ) := by
  have he : Hs.realPhysical (Nat.cast_nonneg 2) (p.order 2 t) =
      Hs.realPhysical (Nat.cast_nonneg j) (p.order j t) := by
    apply Sobolev.embedL2_injective
    rw [Hs.embedL2_realPhysical,Hs.embedL2_realPhysical]
    apply (Lp.fourierTransformₗᵢ Plane _).injective
    refine Lp.ext ((Hs.fourier_physical _ _).trans (EventuallyEq.trans ?_
      (Hs.fourier_physical _ _).symm))
    have hh (i : ℕ) : (p.order 0 t).val.frequency =ᵐ[volume] (p.order i t).val.frequency := by
      rw [← p.common i t ht]
      exact realLower_frequency _ _
    exact (hh 2).symm.trans (hh j)
  rw [← he]
  exact Hs.realRepresentative_ae (d := 2) (s := ((2:ℕ):ℝ)) (by norm_num)
    (p.order 2 t) (Nat.cast_nonneg 2)

theorem empty_sup {ι : Type*} [IsEmpty ι] (f : ι → ℝ≥0∞) : (⨆ i, f i) = 0 := by simp

end Curvature.Parabolic.Continuation
