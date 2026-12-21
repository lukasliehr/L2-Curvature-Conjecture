import Curvature.Introduction.Development.Shift.Time

/-!
# The clock interval retained for a restart

For `st:classical-assembly:leaf-data`, a later time ensures that the
retained interval is nontrivial. Its upper endpoint need not be attained.
-/

open Set
noncomputable section

namespace Curvature.Time.Forward

variable {J : Forward} (s b : J) (hsb : s < b)

def suffix (hsb : s < b) : Domain where
  carrier := J.carrier ∩ Ici s.val
  connected := J.connected.inter ordConnected_Ici
  proper := ⟨s.val,⟨s.property,mem_Ici.mpr (le_refl _)⟩,b.val,⟨b.property,mem_Ici.mpr hsb.le⟩,hsb⟩

theorem suffix_subset : (suffix s b hsb).carrier ⊆ J.carrier := inter_subset_left

theorem suffix_least : IsLeast (suffix s b hsb).carrier s.val :=
  ⟨⟨s.property,mem_Ici.mpr (le_refl _)⟩,fun _ h => h.2⟩

def fromTime (hsb : s < b) : Forward :=
  (suffix s b hsb).rebase (suffix_least s b hsb)

theorem fromTime_carrier :
    (fromTime s b hsb).carrier = (fun r => r-s.val) '' (J.carrier ∩ Ici s.val) :=
  (suffix s b hsb).rebase_carrier (suffix_least s b hsb)

theorem mem_fromTime {r : ℝ} :
    r ∈ (fromTime s b hsb).carrier ↔ s.val + r ∈ J.carrier ∧ s.val ≤ s.val + r := Iff.rfl

end Curvature.Time.Forward
