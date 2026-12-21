import Curvature.Registration.Prefix.Induction.Schedule
import Curvature.Registration.Prefix.Initial

/-!
# Uniform curvature estimates by covariant commutation

Lemma 130.18 (`st:fd195-2:induction`). Choose the entire sequence
of constants, with decreasing positive widths, before fixing the
physical prefix, its top order, or a family. The hypotheses on the
physical development only require finiteness through that order.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Parameters

open Extension.Classical (Choices Setup)
open Induction (schedule width_range width_decreasing)

universe u v w z a b k
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {m j : ℕ}
    {V : Family.Witness.{u,v,w,z,a,b} s cStar Cext M}
    {A : NormalizedInput.{a,b} s cStar Cext M η}
    {B : Terminal.Bounds.{a,b,z,z,v,w} A}
    (P : Parameters V A B) (hK : 0 ≤ K) (hv : 0 < v₀) (Tlow : ℝ)

def stage (j : ℕ) := schedule P hK hv Tlow (fun j => PhysicalPrefix.initialFactor j hv) j
def C (j : ℕ) := (P.stage hK hv Tlow j).C
def τ (j : ℕ) := (P.stage hK hv Tlow j).τ

theorem C_ge (j : ℕ) : 1 ≤ P.C hK hv Tlow j := (P.stage hK hv Tlow j).one_le

theorem τ_mem (j : ℕ) : P.τ hK hv Tlow j ∈ Ioc (0:ℝ) P.τg :=
  width_range P hK hv Tlow _ j

theorem τ_decreasing (j : ℕ) : P.τ hK hv Tlow (j+1) ≤ P.τ hK hv Tlow j :=
  width_decreasing P hK hv Tlow _ j

variable (X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m)

private theorem start (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ m) :
    X.h j X.start ≤ PhysicalPrefix.initialFactor j hv * X.Q j :=
  X.initial_ambient hj hm

theorem scaled_estimate (hj : 1 ≤ j) (hm : j ≤ m) :
    X.sup j ≤ ENNReal.ofReal (P.C hK hv Tlow j) * X.Qₑ j :=
  Induction.scaled P hK hv X _ (P.start hK hv Tlow X) hj hm

theorem original_estimate (hj : 1 ≤ j) (hm : j ≤ m) :
    (⨆ t : X.W.J, X.W.dev.H t j) ≤
      ENNReal.ofReal (((P.r hK hv)^j)⁻¹ * P.C hK hv Tlow j) * X.W.D.P j :=
  Induction.original P hK hv X _ (P.start hK hv Tlow X) hj hm

theorem family_estimate (hj : 1 ≤ j) (hm : j ≤ m)
    {l t : X.W.J} {hlt : l < t} {ι : Type k} (Z : P.Registered hK hv X l t hlt ι)
    (ht : t.val-l.val ≤ P.c₁ * P.r hK hv * P.τ hK hv Tlow j) :
    Sequence.ellTwo (fun i => (Z.family.I i).totalY j) ≤
      ENNReal.ofReal (P.C hK hv Tlow j) * X.Qₑ j :=
  Induction.all_families P hK hv X _ (P.start hK hv Tlow X) hj hm Z ht

end Curvature.Registration.Prefix.Parameters
