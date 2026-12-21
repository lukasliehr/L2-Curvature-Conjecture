import Curvature.Sharp.Lists.Weak
import Curvature.Sharp.Setting.Slices

/-!
# The scalar and coordinate energies

The initial traces are those of the same continuous time sections
as in the definition of the energy. Their Fourier formulas retain
the exact half-derivative weight.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

namespace Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {T : ℝ} (u : Energy T V) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) (i : ι)

attribute [local instance] complete

theorem initial_frequency :
    (𝓕 (u.value 0) : L2Class 2 V) =ᵐ[volume] u.initial.frequency := by
  rw [← u.initial_eq]
  exact Hs.fourier_physical _ _

theorem component_initial :
    (u.component b i).initial = coordinateH b i (1/2) u.initial := by
  apply Hs.frequency_ext
  refine (u.component b i).initial_frequency.symm.trans (EventuallyEq.trans ?_
    (coordinateH_frequency b i u.initial).symm)
  rw [component_value _ _ _ ⟨le_rfl,u.pos.le⟩,coordinate_fourier]
  exact (coordinateLp_apply b i _).trans (u.initial_frequency.fun_comp (coord b i))

theorem component_bound : (u.component b i).E ≤ u.E := by
  rw [← ENNReal.ofReal_le_ofReal_iff u.E_nonneg,E_enorm,E_enorm,component_initial]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact eLpNorm_coord b i _ _ u.dt
  · exact eLpNorm_mono (u.post_gradient_le ((coord b i).restrictScalars ℝ) (coord_norm b i))
  · exact eLpNorm_coord b i _ _ u.v
  · exact enorm_le_iff_norm_le.mpr (coordinateH_norm b i u.initial)

theorem conjugate_initial (w : Energy T ℂ) :
    w.conjugate.initial = Hs.scalarConj (1/2) 2 w.initial := by
  apply Hs.frequency_ext
  refine w.conjugate.initial_frequency.symm.trans (EventuallyEq.trans ?_
    (Hs.scalarConj_frequency w.initial).symm)
  rw [conjugate_value _ ⟨le_rfl,w.pos.le⟩]
  have hn := Measure.measurePreserving_neg (volume : Measure X)
  exact (fourier_star _).trans ((hn.quasiMeasurePreserving.ae_eq_comp w.initial_frequency).fun_comp conj)

theorem conjugate_eq (w : Energy T ℂ) : w.conjugate.E = w.E := by
  have hd : eLpNorm w.conjugate.dx 2 (slab T) = eLpNorm w.dx 2 (slab T) :=
    eLpNorm_congr_norm_ae (.of_forall
      (w.post_gradient_eq Complex.conjCLE.toContinuousLinearMap Complex.norm_conj))
  have ht : eLpNorm w.conjugate.dt 2 (slab T) = eLpNorm w.dt 2 (slab T) :=
    eLpNorm_congr_norm_ae (.of_forall fun _ => Complex.norm_conj _)
  have hv : eLpNorm w.conjugate.v 2 (slab T) = eLpNorm w.v 2 (slab T) :=
    eLpNorm_congr_norm_ae (.of_forall fun _ => Complex.norm_conj _)
  rw [E,E,ht,hd,hv,conjugate_initial,LinearIsometryEquiv.norm_map]

end Energy
end Curvature.Sharp
