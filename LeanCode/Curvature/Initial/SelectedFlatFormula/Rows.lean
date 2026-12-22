import Curvature.Initial.SelectedFlat
import Curvature.Initial.SelectedUnscaled.Basic
import Curvature.FIO.Coercivity.Identification

/-!
# Fourier realization of both Cauchy rows at zero

In the flat case of theorem 68.8, transform only the absolute derivative of
the position. Its radial multiplier cancels the inverse radius on the core.
-/

open Filter MeasureTheory
noncomputable section

namespace Curvature.Initial.SelectedFlatFormula
open FIO (H frequency)
open FIO.Weights (base base_dense)
open Inversion (Inputs Data Dstar Sign)
open Optical.NormalData (plus minus)
open FIO.Coercivity (position mass transform mass_ae transform_radial radial_core)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable (D : Data SelectedFlat.metric SelectedFlat.metric Inversion.flat (3/2))

theorem flat_M (σ : Sign) (f : Dstar) :
    ⇑(frequency.symm f.val) =ᵐ[volume] Inversion.M D σ f := by
  rw [Inversion.M_apply,PhysicalSeed.flat_signed,← Bounds.scalar]
  exact Bounds.flat (Bounds.annular f)

theorem flat_Q (σ : Sign) (f : Dstar) :
    ⇑(frequency.symm f.val) =ᵐ[volume] Inversion.Q D σ f := by
  have hc : (fun z => (Inversion.c SelectedFlat.metric Inversion.flat σ z : ℂ)) =
      (fun _ => 1) := by
    funext z
    rw [SelectedFlat.c_eq σ z.1 z.2,Complex.ofReal_one]
  rw [Inversion.Q_apply,hc]
  exact flat_M D σ f

theorem flat_mass (σ : Sign) (f : Dstar) : transform (mass D σ f) = f.val := by
  have hm : Sobolev.Hs.physical zero_le_one (mass D σ f) = frequency.symm f.val :=
    Lp.ext ((mass_ae D σ f).trans (flat_M D σ f).symm)
  change frequency (Sobolev.Hs.physical zero_le_one (mass D σ f)) = _
  rw [hm,frequency.apply_symm_apply]

theorem flat_position (σ : Sign) (f : Dstar) : position D σ f = f.val := by
  have hh := transform_radial (mass D σ (Inversion.radius.symm f))
  rw [flat_mass] at hh
  exact (hh.unique (radial_core _)).trans
    (congrArg Subtype.val (Inversion.radius.apply_symm_apply f))

variable {D} (r : CauchyRows.Rows D 4)

theorem core (f : Inputs) :
    frequency (r.A (base f) 0) = f.1.val + f.2.val ∧
    frequency (r.A (base f) 1) = f.1.val - f.2.val := by
  constructor
  · rw [(r.realizes f).1,FIO.Coercivity.first_row,flat_position,flat_position]
  have ht := (r.realizes f).2
  rw [(Inversion.initial_formula D f).2] at ht
  have hh : r.A (base f) 1 = frequency.symm f.1.val - frequency.symm f.2.val :=
    Lp.ext (ht.trans ((Lp.coeFn_sub _ _).trans
      ((flat_Q D plus f.1).sub (flat_Q D minus f.2))).symm)
  rw [hh,map_sub,frequency.apply_symm_apply,frequency.apply_symm_apply]

theorem rows (h : H) :
    frequency (r.A h 0) = h 0 + h 1 ∧ frequency (r.A h 1) = h 0 - h 1 := by
  have hc (i : Fin 2) : Continuous (fun x : H => frequency (r.A x i)) :=
    frequency.continuous.comp ((PiLp.continuous_apply 2 _ i).comp r.A.continuous)
  have he (i : Fin 2) : Continuous (fun x : H => x i) := PiLp.continuous_apply 2 _ i
  constructor
  · exact congrFun (base_dense.equalizer (hc 0) ((he 0).add (he 1))
      (funext fun f => (core r f).1)) h
  exact congrFun (base_dense.equalizer (hc 1) ((he 0).sub (he 1))
    (funext fun f => (core r f).2)) h

end Curvature.Initial.SelectedFlatFormula
