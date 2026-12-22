import Curvature.Optical.Bootstrap.Low

/-!
# A common component energy bound for the optical fields

For `st:fd112-2:shear` and `st:fd112-2:torsion` work with the actual
parallel lists on the selected face. Take the trace and remove it
with constant linear maps on the full two-tensor list. The expansion
is available both as a one-entry list and as a real scalar.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_congr)
open Heat (Profiles)
open Low (flat incomingCost linearCost linear_bound)

variable {s K₀ h η : ℝ} {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s)

def traceScalar : Low.Pair →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.elim0 : Sharp.Frame.Word 0)).comp Low.trace

def fieldCost (K₀ : ℝ) :=
  max (flat K₀ 1) (max (flat K₀ 2) (max (incomingCost K₀)
    (max (linearCost (Massive.stfProject ℝ) (flat K₀ 2))
      (max (linearCost Low.trace (flat K₀ 2)) (linearCost traceScalar (flat K₀ 2))))))

theorem fieldCost_pos (K₀ : ℝ) : 0 < fieldCost K₀ :=
  (Low.flat_pos K₀ 1).trans_le (le_max_left _ _)

private theorem costs (K₀ : ℝ) :
    flat K₀ 1 ≤ fieldCost K₀ ∧ flat K₀ 2 ≤ fieldCost K₀ ∧
    incomingCost K₀ ≤ fieldCost K₀ ∧
    linearCost (Massive.stfProject ℝ) (flat K₀ 2) ≤ fieldCost K₀ ∧
    linearCost Low.trace (flat K₀ 2) ≤ fieldCost K₀ ∧
    linearCost traceScalar (flat K₀ 2) ≤ fieldCost K₀ := by
  simpa only [fieldCost,max_le_iff] using le_refl (fieldCost K₀)

include A in
private theorem promote {u : ℝ≥0∞} {B : ℝ} (hb : B ≤ fieldCost K₀)
    (hu : u ≤ ENNReal.ofReal (B * η)) : u ≤ ENNReal.ofReal (fieldCost K₀ * η) :=
  hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb A.positive.le))

theorem chi_energy :
    energy s (A.setting.list A.setting.χ) ≤ ENNReal.ofReal (fieldCost K₀ * η) :=
  promote A (costs K₀).2.1 A.chi_flat

theorem incoming_energy :
    energy s (A.setting.list A.setting.χBar) ≤ ENNReal.ofReal (fieldCost K₀ * η) :=
  promote A (costs K₀).2.2.1 A.incoming_flat

theorem zeta_energy :
    energy s (A.setting.list A.setting.zeta) ≤ ENNReal.ofReal (fieldCost K₀ * η) :=
  promote A (costs K₀).1 (A.flat_size A.setting.zeta_smooth A.zeta)

theorem kappaBar_energy :
    energy s (A.setting.list A.setting.kappaBar) ≤ ENNReal.ofReal (fieldCost K₀ * η) :=
  promote A (costs K₀).1 (A.flat_size A.setting.kappaBar_smooth A.kappaBar)

theorem shear_energy :
    energy s (A.setting.list A.H) ≤ ENNReal.ofReal (fieldCost K₀ * η) := by
  have he : A.setting.list A.H =ᵐ[slab s] Massive.stfProject ℝ ∘ A.setting.list A.setting.χ :=
    (RaySup.mem_strip s).mono fun _ hz =>
      A.removed_list (F := A.setting.χ) hz (A.outgoing_symm hz)
  rw [energy_congr he]
  exact promote A (costs K₀).2.2.2.1 (linear_bound C _ A.chi_flat)

theorem tau_energy : energy s (A.setting.list (scalarField A.tau)) ≤
    ENNReal.ofReal (fieldCost K₀ * η) := by
  have he : A.setting.list (scalarField A.tau) =ᵐ[slab s] Low.trace ∘ A.setting.list A.setting.χ :=
    (RaySup.mem_strip s).mono fun _ hz => A.trace_list (F := A.setting.χ) hz
  rw [energy_congr he]
  exact promote A (costs K₀).2.2.2.2.1 (linear_bound C _ A.chi_flat)

theorem tau_scalar_energy : energy s A.tau ≤ ENNReal.ofReal (fieldCost K₀ * η) := by
  have he : A.tau =ᵐ[slab s] traceScalar ∘ A.setting.list A.setting.χ := by
    filter_upwards [RaySup.mem_strip s] with z hz
    rw [Function.comp_apply,traceScalar,ContinuousLinearMap.comp_apply,← A.trace_list hz]
    change A.tau z = A.setting.list (scalarField A.tau) z Fin.elim0
    rw [Hodge.Setting.list,Sharp.Frame.components_apply,Tensor.scalar_component,
      scalarField,LinearEquiv.apply_symm_apply]
  rw [energy_congr he]
  exact promote A (costs K₀).2.2.2.2.2 (linear_bound C _ A.chi_flat)

end Curvature.Optical.Bootstrap.Resolvent
