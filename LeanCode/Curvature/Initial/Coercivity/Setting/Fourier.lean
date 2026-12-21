import Curvature.FIO.Coupled.Fourier
import Curvature.Fourier.Normalization.Integral
import Curvature.Measure.Coarea.Polar

/-!
# Scalar angular-frequency coordinates

Definition 59.1 (`st:initial-coercivity:setting`), part (N1).
Use the same unitary operator as the coupled problem and identify
its two integral representatives with the general normalization.
The polar decomposition uses `Coarea.Polar.polar_nonneg`.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.Coercivity
open FIO (Scalar X)
open Fourier.Normalization (frequency representative)

theorem scalar_frequency :
    FIO.frequency = frequency (d := 3) (E := ℂ) := by
  ext f : 1
  apply Lp.ext
  exact (FIO.frequency_apply f).trans (by
    simpa only [Nat.cast_ofNat] using (Fourier.Normalization.frequency_apply f).symm)

theorem scalar_integrals {f : X → ℂ} (hf : Integrable f) (hm : MemLp f 2) :
    (Continuous (representative (-1) f) ∧
      ⇑(FIO.frequency (hm.toLp f)) =ᵐ[volume] representative (-1) f) ∧
    (Continuous (representative 1 f) ∧
      ⇑(FIO.frequency.symm (hm.toLp f)) =ᵐ[volume] representative 1 f) := by
  rw [scalar_frequency]
  exact ⟨Fourier.Normalization.forward_integral hf hm,Fourier.Normalization.inverse_integral hf hm⟩

theorem scalar_unitary (f g : Scalar) :
    Sobolev.pairing ℂ (FIO.frequency f) (FIO.frequency g) = ∫ x, f x * star (g x) ∧
    FIO.frequency.symm (FIO.frequency f) = f ∧ FIO.frequency (FIO.frequency.symm f) = f :=
  ⟨(FIO.frequency_pair f g).trans (FIO.pairing_integral f g),
    FIO.frequency.symm_apply_apply _,FIO.frequency.apply_symm_apply _⟩

end Curvature.Initial.Coercivity
