import Curvature.FIO.Coercivity.Coupled
import Curvature.FIO.Coercivity.Physical
import Curvature.FIO.Coercivity.Fourier

/-!
# Identifying the actual Cauchy rows

Lemma 26.11 (`st:fd028-2:coercivity`). The graph construction
agrees with the given position isometry and the actual signed
velocity representative. In particular every annular input lies
in the original domain of the realized data map.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Initial
open Initial.Inversion (Data Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Sobolev (Hs axis)
open Homogeneous (First)

variable {g gbar : Field} {u : Seed} (D : Data g gbar u (3/2)) (σ : Sign)

open Optical.NormalData (plus minus)
open Weights (Core base)

theorem position_sum (h : Core) :
    Inversion.positionClass D h =
      mass D plus (r.symm h.1) + mass D minus (r.symm h.2) := by
  refine Inversion.Classes.unique (Inversion.position_ae D h) ?_
  rw [map_add,Inversion.position_formula]
  exact (Lp.coeFn_add _ _).trans ((mass_ae D plus _).add (mass_ae D minus _))

theorem first_row (h : Core) :
    frequency (Inversion.initial D h).1 = position D plus h.1 + position D minus h.2 := by
  change differentiated (Inversion.positionClass D h) = _
  rw [position_sum,map_add]
  rfl

def Realizes (D : Data g gbar u (3/2)) (A : H → G) : Prop :=
  ∀ h : Core, A (base h) 0 = (Inversion.initial D h).1 ∧
    ⇑(A (base h) 1) =ᵐ[volume] (Inversion.initial D h).2.val

namespace Realizes
variable {D : Data g gbar u (3/2)} {A : H → G} (ha : Realizes D A)
include ha

theorem mem_domain (h : Core) : h ∈ Inversion.domain D :=
  (Lp.memLp (A (base h) 1)).ae_eq (ha h).2

theorem domain_top : Inversion.domain D = ⊤ :=
  top_unique fun h _ => ha.mem_domain h

theorem data_eq (h : Inversion.domain D) : A (base h.val) = Inversion.dataMap D h := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (ha h.val).1.trans (Inversion.dataMap_eq D h).1.symm
  · exact Lp.ext ((ha h.val).2.trans (Inversion.dataMap_eq D h).2.symm)

theorem eq {B : H → G} (hb : Realizes D B) (hA : Continuous A) (hB : Continuous B) : A = B := by
  apply Weights.base_dense.equalizer hA hB
  funext h
  exact (ha.data_eq ⟨h,ha.mem_domain h⟩).trans (hb.data_eq ⟨h,ha.mem_domain h⟩).symm

end Realizes

namespace Hypotheses
variable {D : Data g gbar u (3/2)} {d : Branch.Data} {τ : ℝ} (a : Hypotheses D d τ)

def extension : Weights.Extension ((a.model plus).J (a.model minus))
    ((a.model plus).S (a.model minus)) :=
  Classical.choice ((a.model plus).transfer (a.model minus) a.threshold)

def A : H ≃L[ℂ] G := a.extension.baseEquiv.trans fourier.symm.toContinuousLinearEquiv

def A₁ : X₁ ≃L[ℂ] H₁ :=
  a.extension.firstEquiv.trans firstFourier.symm.toContinuousLinearEquiv

theorem on_core (h : Core) :
    a.A (base h) = fourier.symm ((a.model plus).S₀ (a.model minus) h) := by
  change fourier.symm (a.extension.baseEquiv (base h)) = _
  rw [a.extension.agree,Model.S_value]

theorem realizes : Realizes D a.A := by
  intro h
  rw [a.on_core,Model.S₀_apply]
  constructor
  · change frequency.symm (position D plus h.1 + position D minus h.2) = _
    rw [← first_row,frequency.symm_apply_apply]
  · change ⇑(frequency.symm ((a.model plus).Q h.1 - (a.model minus).Q h.2)) =ᵐ[volume] _
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((a.velocity_ae plus h.1).sub (a.velocity_ae minus h.2))

theorem compatible (h : X₁) : Inversion.values (a.A₁ h) = a.A (value h) := by
  change Inversion.values (firstFourier.symm (a.extension.firstEquiv h)) =
    fourier.symm (a.extension.baseEquiv (value h))
  rw [inverse_value,a.extension.carry]

theorem base_bounds (h : H) : 1/2 * ‖h‖ ≤ ‖a.A h‖ ∧ ‖a.A h‖ ≤ 3 * ‖h‖ := by
  change 1/2 * ‖h‖ ≤ ‖fourier.symm (a.extension.baseEquiv h)‖ ∧
    ‖fourier.symm (a.extension.baseEquiv h)‖ ≤ _
  rw [fourier.symm.norm_map]
  obtain ⟨hl,hu⟩ := a.extension.base_bounds h
  constructor <;> linarith only [hl,hu,norm_nonneg h]

theorem derivative_bounds (h : X₁) :
    1/4 * ‖radius h‖ ≤ ‖Inversion.derivatives (a.A₁ h)‖ ∧
    ‖Inversion.derivatives (a.A₁ h)‖ ≤ 4 * ‖radius h‖ := by
  change 1/4 * ‖radius h‖ ≤ ‖Inversion.derivatives (firstFourier.symm (a.extension.firstEquiv h))‖ ∧
    ‖Inversion.derivatives (firstFourier.symm (a.extension.firstEquiv h))‖ ≤ _
  rw [inverse_norm]
  obtain ⟨hl,hu⟩ := a.extension.radius_bounds h
  constructor <;> linarith only [hl,hu,norm_nonneg (radius h)]

end Hypotheses
end Curvature.FIO.Coercivity
