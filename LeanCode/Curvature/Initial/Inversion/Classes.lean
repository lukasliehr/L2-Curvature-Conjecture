import Curvature.FIO.Homogeneous.Gradient
import Curvature.Sobolev.Inclusion

/-!
# Classes of smooth functions equal to given representatives near infinity

Definition 67.1 (`st:initial-inversion:setting`), part (3).
A smooth compactly supported correction lies in every Sobolev
space. Keep the representatives and prove linearity by uniqueness
of the physical value. The homogeneous representative uses the
same function in L⁶.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Initial.Inversion
open FIO (Scalar)
open FIO.Homogeneous (Dot First includeH1 includeH1_value)
open Sobolev (Hs L2Class Domain)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace Classes

variable {f g : Domain 3 → ℂ}

theorem correction (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {R : ℝ} (he : ∀ x, R ≤ ‖x‖ → f x = g x)
    {u : First} (hu : ⇑(Hs.physical zero_le_one u) =ᵐ[volume] g) :
    ∃ v : First, ⇑(Hs.physical zero_le_one v) =ᵐ[volume] f := by
  have hc : HasCompactSupport (f - g) := by
    refine (isCompact_closedBall (0 : Domain 3) R).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun h => hx (sub_eq_zero.mpr (he x h.le))
  let φ := hc.toSchwartzMap (hf.sub hg)
  refine ⟨u + Hs.ofSchwartz 1 φ,?_⟩
  rw [map_add,Hs.physical_ofSchwartz]
  filter_upwards [Lp.coeFn_add (Hs.physical zero_le_one u) (φ.toLp 2),hu,φ.coeFn_toLp 2]
    with x h₁ h₂ h₃
  rw [h₁,Pi.add_apply,h₂,h₃]
  change g x + (f x - g x) = f x
  abel

theorem unique {v w : First}
    (hv : ⇑(Hs.physical zero_le_one v) =ᵐ[volume] f)
    (hw : ⇑(Hs.physical zero_le_one w) =ᵐ[volume] f) : v = w :=
  Hs.physical_injective zero_le_one (Lp.ext (hv.trans hw.symm))

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Lift the whole family, including zero, by uniqueness in L². -/
def linear (T : M →ₗ[ℂ] (Domain 3 → ℂ))
    (h : ∀ a, ∃ v : First, ⇑(Hs.physical zero_le_one v) =ᵐ[volume] T a) :
    M →ₗ[ℂ] First where
  toFun a := (h a).choose
  map_add' a b := by
    apply unique (h (a+b)).choose_spec
    rw [map_add,map_add]
    exact (Lp.coeFn_add _ _).trans ((h a).choose_spec.add (h b).choose_spec)
  map_smul' c a := by
    apply unique (h (c • a)).choose_spec
    rw [RingHom.id_apply,map_smul,map_smul]
    exact (Lp.coeFn_smul _ _).trans ((h a).choose_spec.const_smul c)

theorem linear_value (T : M →ₗ[ℂ] (Domain 3 → ℂ))
    (h : ∀ a, ∃ v : First, ⇑(Hs.physical zero_le_one v) =ᵐ[volume] T a) (a : M) :
    ⇑(Hs.physical zero_le_one (linear T h a)) =ᵐ[volume] T a :=
  (h a).choose_spec

def energy : First →ₗ[ℂ] Dot where
  toFun := includeH1
  map_add' v w := by
    apply FIO.Homogeneous.ext
    apply (includeH1_value _).trans
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (((includeH1_value v).symm.add
      (includeH1_value w).symm).trans (Lp.coeFn_add _ _).symm)
  map_smul' c v := by
    apply FIO.Homogeneous.ext
    apply (includeH1_value _).trans
    rw [map_smul,RingHom.id_apply]
    exact (Lp.coeFn_smul _ _).trans (((includeH1_value v).symm.const_smul c).trans
      (Lp.coeFn_smul c _).symm)

theorem energy_value {v : First} (h : ⇑(Hs.physical zero_le_one v) =ᵐ[volume] f) :
    ⇑(energy v).value =ᵐ[volume] f ∧ MemLp f 6 volume :=
  let hv := (includeH1_value v).trans h
  ⟨hv,(Lp.memLp (energy v).value).ae_eq hv⟩

end Classes
end Curvature.Initial.Inversion
