import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Time, clock intervals and chart windows

Definition 137.1 (`st:zp-s208:intervals`). The underlying point type
always has the subspace topology. Only a curve domain or a clock
interval requires a pair of distinct members.
-/

open Filter Set
noncomputable section

namespace Curvature.Time

structure Interval where
  carrier : Set ℝ
  connected : OrdConnected carrier

structure Domain extends Interval where
  proper : ∃ a ∈ carrier, ∃ b ∈ carrier, a < b

structure Forward extends Domain where
  zero : (0 : ℝ) ∈ carrier
  nonneg : carrier ⊆ Ici 0
  positive : ∃ b ∈ carrier, 0 < b

instance : CoeSort Interval Type := ⟨fun J => ↥J.carrier⟩
instance : CoeSort Domain Type := ⟨fun J => ↥J.carrier⟩
instance : CoeSort Forward Type := ⟨fun J => ↥J.carrier⟩

namespace Interval

variable (J : Interval)

def coord (s : J) : ℝ := s.val

def extended : Set EReal := (fun x : ℝ => (x : EReal)) '' J.carrier

def lower : EReal := sInf J.extended

def upper : EReal := sSup J.extended

def lowerEnd : Set J := {s | (s.val : EReal) = J.lower}

def upperEnd : Set J := {s | (s.val : EReal) = J.upper}

def ends : Set ℝ := J.coord '' J.lowerEnd ∪ J.coord '' J.upperEnd

structure Window where
  carrier : Set J
  nonempty : carrier.Nonempty
  connected : OrdConnected carrier
  isOpen : IsOpen carrier

def inclusion {K : Interval} (h : J.carrier ⊆ K.carrier) (s : J) : K :=
  ⟨s.val, h s.property⟩

@[simp] theorem coord_inclusion {K : Interval} (h : J.carrier ⊆ K.carrier) (s : J) :
    K.coord (J.inclusion h s) = J.coord s := rfl

end Interval

namespace Domain

theorem interior_nonempty (J : Domain) : (interior J.carrier).Nonempty := by
  obtain ⟨a,ha,b,hb,hab⟩ := J.proper
  exact (nonempty_Ioo.mpr hab).mono
    (interior_maximal (Ioo_subset_Icc_self.trans (J.connected.out ha hb)) isOpen_Ioo)

end Domain
end Curvature.Time
