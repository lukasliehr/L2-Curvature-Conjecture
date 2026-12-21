import Curvature.Geometry.Time

/-!
# Translating a retained time domain to its minimum

Step 1 of `st:main:restriction`. No upper bound or attained upper
endpoint is required. The change of time preserves the order and
has derivative one, including within the real time sets at their ends.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Time.Domain

variable (K : Domain) {s : ℝ} (hs : IsLeast K.carrier s)

/-- Forward clock on the new development starting at the minimum of K. -/
def rebase : Forward where
  carrier := (fun τ => s + τ) ⁻¹' K.carrier
  connected := K.connected.preimage_mono (fun _ _ h => add_le_add_right h _)
  proper := by
    obtain ⟨x,hx,y,hy,hxy⟩ := K.proper
    exact ⟨0,show s + 0 ∈ K.carrier by rw [add_zero]; exact hs.1,
      y - s,show s + (y-s) ∈ K.carrier by rwa [add_sub_cancel],
      sub_pos.mpr ((hs.2 hx).trans_lt hxy)⟩
  zero := show s + 0 ∈ K.carrier by rw [add_zero]; exact hs.1
  nonneg := by
    intro τ hτ
    have H := hs.2 (show s + τ ∈ K.carrier from hτ)
    change 0 ≤ τ
    linarith
  positive := by
    obtain ⟨x,hx,y,hy,hxy⟩ := K.proper
    exact ⟨y - s,show s + (y-s) ∈ K.carrier by rwa [add_sub_cancel],
      sub_pos.mpr ((hs.2 hx).trans_lt hxy)⟩

theorem rebase_carrier : (K.rebase hs).carrier = (fun r => r-s) '' K.carrier := by
  ext τ
  constructor
  · intro hτ
    exact ⟨s+τ,hτ,by ring⟩
  · rintro ⟨r,hr,rfl⟩
    change s + (r-s) ∈ K.carrier
    rwa [add_sub_cancel]

def oldTime : K.rebase hs ≃ₜ K where
  toFun τ := ⟨s + τ.val,τ.property⟩
  invFun r := ⟨r.val - s,show s + (r.val-s) ∈ K.carrier by rw [add_sub_cancel]; exact r.property⟩
  left_inv τ := Subtype.ext (show s + τ.val - s = τ.val by ring)
  right_inv r := Subtype.ext (add_sub_cancel _ _)
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

theorem oldTime_strictMono : StrictMono (K.oldTime hs) := by
  intro x y he
  exact add_lt_add_right (show x.val < y.val from he) s

theorem oldTime_lower (τ : K.rebase hs) :
    τ ∈ (K.rebase hs).lowerEnd ↔ K.oldTime hs τ ∈ K.lowerEnd := by
  rw [K.lowerEnd_iff,(K.rebase hs).lowerEnd_iff]
  exact ⟨fun h r => by
    obtain ⟨r,rfl⟩ := (K.oldTime hs).surjective r
    exact (K.oldTime_strictMono hs).monotone (h r),
    fun h r => (K.oldTime_strictMono hs).le_iff_le.mp (h _)⟩

theorem oldTime_upper (τ : K.rebase hs) :
    τ ∈ (K.rebase hs).upperEnd ↔ K.oldTime hs τ ∈ K.upperEnd := by
  rw [K.upperEnd_iff,(K.rebase hs).upperEnd_iff]
  exact ⟨fun h r => by
    obtain ⟨r,rfl⟩ := (K.oldTime hs).surjective r
    exact (K.oldTime_strictMono hs).monotone (h r),
    fun h r => (K.oldTime_strictMono hs).le_iff_le.mp (h _)⟩

theorem translated_ends (r : K) :
    r.val - s ∈ (K.rebase hs).ends ↔ r.val ∈ K.ends := by
  let τ := (K.oldTime hs).symm r
  change τ.val ∈ (K.rebase hs).ends ↔ _
  rw [(K.rebase hs).ends_iff,K.ends_iff,← (K.rebase hs).mem_lowerEnd_iff τ,
    ← (K.rebase hs).mem_upperEnd_iff τ,← K.mem_lowerEnd_iff r,← K.mem_upperEnd_iff r,
    K.oldTime_lower hs,K.oldTime_upper hs,(K.oldTime hs).apply_symm_apply]

theorem translated_interior (r : K) :
    r.val - s ∈ interior (K.rebase hs).carrier ↔ r.val ∈ interior K.carrier := by
  let τ := (K.oldTime hs).symm r
  change τ.val ∈ interior (K.rebase hs).carrier ↔ _
  rw [(K.rebase hs).interior_iff τ,K.interior_iff r,K.oldTime_lower hs,
    K.oldTime_upper hs,(K.oldTime hs).apply_symm_apply]

theorem translated_derivatives (r : K) :
    HasDerivWithinAt (fun x => x-s) 1 K.carrier r ∧
    HasDerivWithinAt (fun τ => s+τ) 1 (K.rebase hs).carrier (r.val - s) :=
  ⟨((hasDerivAt_id' r.val).sub_const s).hasDerivWithinAt,
    ((hasDerivAt_id' _).const_add s).hasDerivWithinAt⟩

end Curvature.Time.Domain
