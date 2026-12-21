import Curvature.Einstein.Cap.Collar.Basic
import Curvature.Geometry.Time.Ends

/-!
# Signed translation at an included endpoint

An interval of positive length admits a one-sided window off the
opposite endpoint. The translation by the given endpoint is an open
embedding into the interval with its relative topology.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Einstein.Cap

variable {J : Time.Domain} {c : J} {ε b : ℝ}

def Inward (J : Time.Domain) (c : J) (ε : ℝ) : Prop :=
  (ε = 1 ∧ c ∈ J.lowerEnd) ∨ (ε = -1 ∧ c ∈ J.upperEnd)

namespace Inward

theorem width (h : Inward J c ε) :
    ∃ b : ℝ, 0 < b ∧ MapsTo (fun s => c.val+s) (window ε b) J.carrier ∧
      ∀ s ∈ window ε b, c.val+s ∈ J.ends ↔ s = 0 := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨d,hd⟩ := (J.not_upperEnd_iff c).mp (disjoint_left.mp J.ends_disjoint h)
    have hcd : c.val < d.val := hd
    refine ⟨d.val-c.val,sub_pos.mpr hcd,?_,?_⟩
    · rintro s ⟨hs,ht⟩
      exact J.connected.out c.property d.property (show c.val+s ∈ Icc c.val d.val by
        constructor <;> linarith)
    · rintro s ⟨hs,ht⟩
      rw [J.ends_iff]
      constructor
      · rintro (hl|hu)
        · linarith [hl.2 c.property]
        · linarith [hu.2 d.property]
      · rintro rfl
        rw [add_zero]
        exact .inl ((J.mem_lowerEnd_iff c).mp h)
  · obtain ⟨d,hd⟩ := (J.not_lowerEnd_iff c).mp (disjoint_right.mp J.ends_disjoint h)
    have hdc : d.val < c.val := hd
    refine ⟨c.val-d.val,sub_pos.mpr hdc,?_,?_⟩
    · rintro s ⟨hs,ht⟩
      exact J.connected.out d.property c.property (show c.val+s ∈ Icc d.val c.val by
        constructor <;> linarith)
    · rintro s ⟨hs,ht⟩
      rw [J.ends_iff]
      constructor
      · rintro (hl|hu)
        · linarith [hl.2 d.property]
        · linarith [hu.2 c.property]
      · rintro rfl
        rw [add_zero]
        exact .inr ((J.mem_upperEnd_iff c).mp h)

theorem translation (h : Inward J c ε)
    (ht : MapsTo (fun s => c.val+s) (window ε b) J.carrier) :
    Topology.IsOpenEmbedding (fun s : window ε b => (⟨c.val+s.val,ht s.property⟩ : J)) := by
  let f : window ε b → J := fun s => ⟨c.val+s.val,ht s.property⟩
  have he : Topology.IsEmbedding f := by
    refine .of_comp ((continuous_const.add continuous_subtype_val).subtype_mk _)
      (continuous_subtype_val (p := fun s => s ∈ J.carrier)) ?_
    exact (Homeomorph.addLeft c.val).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hr : range f = (fun r : J => ε * (r.val-c.val)) ⁻¹' Iio b := by
    ext r
    constructor
    · rintro ⟨s,rfl⟩
      change ε * (c.val+s.val-c.val) < b
      rw [add_sub_cancel_left]
      exact s.property.2
    · intro hr
      have hh : 0 ≤ ε * (r.val-c.val) := by
        rcases h with ⟨rfl,hl⟩ | ⟨rfl,hu⟩
        · linarith [((J.mem_lowerEnd_iff c).mp hl).2 r.property]
        · linarith [((J.mem_upperEnd_iff c).mp hu).2 r.property]
      exact ⟨⟨r.val-c.val,hh,hr⟩,Subtype.ext (add_sub_cancel _ _)⟩
  refine ⟨he,?_⟩
  rw [hr]
  exact isOpen_Iio.preimage (continuous_const.mul (continuous_subtype_val.sub continuous_const))

end Inward
end Curvature.Einstein.Cap
