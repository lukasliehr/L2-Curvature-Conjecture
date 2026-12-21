import Curvature.Geometry.Time.Basic

/-!
# Attained and missing time endpoints

For `st:zp-s208:intervals`, the extrema in the extended real line
detect the ordinary first and last members of the interval. This also
gives the cofinal points needed in each missing-endpoint filter.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Time

namespace Interval

variable (J : Interval)

theorem lower_le {x : ℝ} (hx : x ∈ J.carrier) : J.lower ≤ x :=
  sInf_le (show (x : EReal) ∈ J.extended from ⟨x,hx,rfl⟩)

theorem le_upper {x : ℝ} (hx : x ∈ J.carrier) : (x : EReal) ≤ J.upper :=
  le_sSup (show (x : EReal) ∈ J.extended from ⟨x,hx,rfl⟩)

theorem lower_lt_iff (b : ℝ) : J.lower < b ↔ ∃ x ∈ J.carrier, x < b := by
  rw [lower,sInf_lt_iff]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,EReal.coe_lt_coe_iff.mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,EReal.coe_lt_coe_iff.mpr h⟩

theorem lt_upper_iff (a : ℝ) : (a : EReal) < J.upper ↔ ∃ x ∈ J.carrier, a < x := by
  rw [upper,lt_sSup_iff]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,EReal.coe_lt_coe_iff.mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,EReal.coe_lt_coe_iff.mpr h⟩

theorem lowerEnd_iff (s : J) : s ∈ J.lowerEnd ↔ ∀ r : J, s ≤ r := by
  change (s.val : EReal) = J.lower ↔ _
  constructor
  · intro hs r
    exact EReal.coe_le_coe_iff.mp (hs.le.trans (J.lower_le r.property))
  · intro hs
    refine le_antisymm (le_sInf ?_) (J.lower_le s.property)
    rintro _ ⟨x,hx,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hs ⟨x,hx⟩)

theorem upperEnd_iff (s : J) : s ∈ J.upperEnd ↔ ∀ r : J, r ≤ s := by
  change (s.val : EReal) = J.upper ↔ _
  constructor
  · intro hs r
    exact EReal.coe_le_coe_iff.mp ((J.le_upper r.property).trans hs.ge)
  · intro hs
    refine le_antisymm (J.le_upper s.property) (sSup_le ?_)
    rintro _ ⟨x,hx,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hs ⟨x,hx⟩)

theorem mem_lowerEnd_iff (s : J) : s ∈ J.lowerEnd ↔ IsLeast J.carrier s.val := by
  rw [J.lowerEnd_iff]
  exact ⟨fun h => ⟨s.property,fun r hr => h ⟨r,hr⟩⟩, fun h r => h.2 r.property⟩

theorem mem_upperEnd_iff (s : J) : s ∈ J.upperEnd ↔ IsGreatest J.carrier s.val := by
  rw [J.upperEnd_iff]
  exact ⟨fun h => ⟨s.property,fun r hr => h ⟨r,hr⟩⟩, fun h r => h.2 r.property⟩

theorem ends_iff (x : ℝ) : x ∈ J.ends ↔ IsLeast J.carrier x ∨ IsGreatest J.carrier x := by
  constructor
  · rintro (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
    · exact .inl ((J.mem_lowerEnd_iff s).mp hs)
    · exact .inr ((J.mem_upperEnd_iff s).mp hs)
  · rintro (h|h)
    · exact .inl ⟨_,(J.mem_lowerEnd_iff ⟨x,h.1⟩).mpr h,rfl⟩
    · exact .inr ⟨_,(J.mem_upperEnd_iff ⟨x,h.1⟩).mpr h,rfl⟩

theorem not_lowerEnd_iff (s : J) : s ∉ J.lowerEnd ↔ ∃ r : J, r < s := by
  simp only [J.lowerEnd_iff,not_forall,not_le]

theorem not_upperEnd_iff (s : J) : s ∉ J.upperEnd ↔ ∃ r : J, s < r := by
  simp only [J.upperEnd_iff,not_forall,not_le]

theorem interior_iff (s : J) :
    s.val ∈ interior J.carrier ↔ s ∉ J.lowerEnd ∧ s ∉ J.upperEnd := by
  rw [J.not_lowerEnd_iff,J.not_upperEnd_iff]
  constructor
  · intro hs
    obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hs)
    obtain ⟨p,hp,hps⟩ := exists_between ha
    obtain ⟨q,hsq,hq⟩ := exists_between hb
    exact ⟨⟨⟨p,hsub ⟨hp,hps.trans hb⟩⟩,hps⟩,⟨⟨q,hsub ⟨ha.trans hsq,hq⟩⟩,hsq⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact interior_maximal (Ioo_subset_Icc_self.trans
      (J.connected.out a.property b.property)) isOpen_Ioo ⟨ha,hb⟩

theorem coord_continuous : Continuous J.coord := continuous_subtype_val

theorem inclusion_continuous {K : Interval} (h : J.carrier ⊆ K.carrier) :
    Continuous (J.inclusion h) := continuous_subtype_val.subtype_mk _

end Interval

namespace Domain

variable (J : Domain)

instance : Nonempty J := by
  obtain ⟨a,ha,_⟩ := J.proper
  exact ⟨⟨a,ha⟩⟩

theorem nontrivial : J.carrier.Nontrivial := by
  obtain ⟨a,ha,b,hb,hab⟩ := J.proper
  exact ⟨a,ha,b,hb,hab.ne⟩

theorem left_or_right (s : J) : (∃ r : J, r < s) ∨ ∃ r : J, s < r := by
  obtain ⟨a,ha,b,hb,hab⟩ := J.proper
  rcases lt_or_ge a s.val with hs|hs
  · exact .inl ⟨⟨a,ha⟩,hs⟩
  · exact .inr ⟨⟨b,hb⟩,hs.trans_lt hab⟩

theorem ends_disjoint : Disjoint J.lowerEnd J.upperEnd := by
  refine disjoint_left.mpr fun s hl hu => ?_
  rcases J.left_or_right s with h|h
  · exact (J.not_lowerEnd_iff s).mpr h hl
  · exact (J.not_upperEnd_iff s).mpr h hu

end Domain

end Curvature.Time
