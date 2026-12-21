import Curvature.Geometry.Time.Ends

/-!
# Approach to the missing ends of a time interval

For `st:zp-s208:intervals`, take the comap of the corresponding filter
on the real line. The basis calculation shows that at every missing end
the resulting filter equals the order filter of the interval subtype.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Time.Interval

variable (J : Interval) {a : ℝ}

def lowerFilter : Filter J :=
  comap J.coord (if J.lower = ⊥ then atBot else 𝓝[>] J.lower.toReal)

def upperFilter : Filter J :=
  comap J.coord (if J.upper = ⊤ then atTop else 𝓝[<] J.upper.toReal)

theorem lowerFilter_of_finite (h : J.lower = a) :
    J.lowerFilter = comap J.coord (𝓝[>] a) := by
  rw [lowerFilter,h,if_neg (EReal.coe_ne_bot a),EReal.toReal_coe]

theorem upperFilter_of_finite (h : J.upper = a) :
    J.upperFilter = comap J.coord (𝓝[<] a) := by
  rw [upperFilter,h,if_neg (EReal.coe_ne_top a),EReal.toReal_coe]

theorem lowerFilter_of_bot (h : J.lower = ⊥) : J.lowerFilter = comap J.coord atBot := by
  rw [lowerFilter,if_pos h]

theorem upperFilter_of_top (h : J.upper = ⊤) : J.upperFilter = comap J.coord atTop := by
  rw [upperFilter,if_pos h]

theorem lowerFilter_basis (h : J.lower = a) :
    J.lowerFilter.HasBasis (fun ε : ℝ => 0 < ε) (fun ε => J.coord ⁻¹' Ioo a (a+ε)) := by
  rw [J.lowerFilter_of_finite h]
  refine ((nhdsGT_basis a).comap J.coord).to_hasBasis ?_ ?_
  · intro b hb
    exact ⟨b-a,sub_pos.mpr hb,by rw [add_sub_cancel]⟩
  · intro ε hε
    exact ⟨a+ε,lt_add_of_pos_right _ hε,Subset.rfl⟩

theorem upperFilter_basis (h : J.upper = a) :
    J.upperFilter.HasBasis (fun ε : ℝ => 0 < ε) (fun ε => J.coord ⁻¹' Ioo (a-ε) a) := by
  rw [J.upperFilter_of_finite h]
  refine ((nhdsLT_basis a).comap J.coord).to_hasBasis ?_ ?_
  · intro b hb
    exact ⟨a-b,sub_pos.mpr hb,by rw [sub_sub_cancel]⟩
  · intro ε hε
    exact ⟨a-ε,sub_lt_self _ hε,Subset.rfl⟩

theorem lowerFilter_bot_basis (h : J.lower = ⊥) :
    J.lowerFilter.HasBasis (fun _ : ℝ => True) (fun b => J.coord ⁻¹' Iio b) := by
  rw [J.lowerFilter_of_bot h]
  refine (atBot_basis.comap J.coord).to_hasBasis ?_ ?_
  · exact fun b _ => ⟨b,trivial,preimage_mono Iio_subset_Iic_self⟩
  · intro b _
    obtain ⟨c,hc⟩ := exists_lt b
    exact ⟨c,trivial,preimage_mono (Iic_subset_Iio.mpr hc)⟩

theorem upperFilter_top_basis (h : J.upper = ⊤) :
    J.upperFilter.HasBasis (fun _ : ℝ => True) (fun b => J.coord ⁻¹' Ioi b) := by
  rw [J.upperFilter_of_top h]
  refine (atTop_basis.comap J.coord).to_hasBasis ?_ ?_
  · exact fun b _ => ⟨b,trivial,preimage_mono Ioi_subset_Ici_self⟩
  · intro b _
    obtain ⟨c,hc⟩ := exists_gt b
    exact ⟨c,trivial,preimage_mono (Ici_subset_Ioi.mpr hc)⟩

theorem lower_lt (h : J.lowerEnd = ∅) (s : J) : J.lower < s.val := by
  refine lt_of_le_of_ne (J.lower_le s.property) fun he => ?_
  exact (Set.eq_empty_iff_forall_notMem.mp h s) he.symm

theorem lt_upper (h : J.upperEnd = ∅) (s : J) : (s.val : EReal) < J.upper := by
  refine lt_of_le_of_ne (J.le_upper s.property) fun he => ?_
  exact (Set.eq_empty_iff_forall_notMem.mp h s) he

variable [Nonempty J]

theorem lower_ne_top : J.lower ≠ ⊤ := by
  obtain ⟨s⟩ := ‹Nonempty J›
  exact ((J.lower_le s.property).trans_lt (EReal.coe_lt_top s.val)).ne

theorem upper_ne_bot : J.upper ≠ ⊥ := by
  obtain ⟨s⟩ := ‹Nonempty J›
  exact ((EReal.bot_lt_coe s.val).trans_le (J.le_upper s.property)).ne'

theorem lowerFilter_eq_atBot (h : J.lowerEnd = ∅) : J.lowerFilter = atBot := by
  by_cases hb : J.lower = ⊥
  · refine (J.lowerFilter_bot_basis hb).eq_of_same_basis (atBot_basis.to_hasBasis ?_ ?_)
    · exact fun s _ => ⟨s.val,trivial,fun _ hr => le_of_lt (show _ < s.val from hr)⟩
    · intro b _
      obtain ⟨x,hx,hxb⟩ := (J.lower_lt_iff b).mp (hb.symm ▸ EReal.bot_lt_coe b)
      exact ⟨⟨x,hx⟩,trivial,fun _ hr => lt_of_le_of_lt hr hxb⟩
  let a := J.lower.toReal
  have ha : J.lower = a := (EReal.coe_toReal J.lower_ne_top hb).symm
  have hs (s : J) : a < s.val :=
    EReal.coe_lt_coe_iff.mp (ha.ge.trans_lt (J.lower_lt h s))
  rw [J.lowerFilter_of_finite ha]
  refine ((nhdsGT_basis a).comap J.coord).eq_of_same_basis (atBot_basis.to_hasBasis ?_ ?_)
  · exact fun s _ => ⟨s.val,hs s,fun _ hr => le_of_lt hr.2⟩
  · intro b hab
    obtain ⟨x,hx,hxb⟩ := (J.lower_lt_iff b).mp (ha.le.trans_lt (EReal.coe_lt_coe_iff.mpr hab))
    exact ⟨⟨x,hx⟩,trivial,fun r hr => ⟨hs r,lt_of_le_of_lt hr hxb⟩⟩

theorem upperFilter_eq_atTop (h : J.upperEnd = ∅) : J.upperFilter = atTop := by
  by_cases ht : J.upper = ⊤
  · refine (J.upperFilter_top_basis ht).eq_of_same_basis (atTop_basis.to_hasBasis ?_ ?_)
    · exact fun s _ => ⟨s.val,trivial,fun _ hr => le_of_lt (show s.val < _ from hr)⟩
    · intro b _
      obtain ⟨x,hx,hbx⟩ := (J.lt_upper_iff b).mp (ht.symm ▸ EReal.coe_lt_top b)
      exact ⟨⟨x,hx⟩,trivial,fun _ hr => lt_of_lt_of_le hbx hr⟩
  let a := J.upper.toReal
  have ha : J.upper = a := (EReal.coe_toReal ht J.upper_ne_bot).symm
  have hs (s : J) : s.val < a :=
    EReal.coe_lt_coe_iff.mp ((J.lt_upper h s).trans_le ha.le)
  rw [J.upperFilter_of_finite ha]
  refine ((nhdsLT_basis a).comap J.coord).eq_of_same_basis (atTop_basis.to_hasBasis ?_ ?_)
  · exact fun s _ => ⟨s.val,hs s,fun _ hr => le_of_lt hr.1⟩
  · intro b hba
    obtain ⟨x,hx,hbx⟩ := (J.lt_upper_iff b).mp ((EReal.coe_lt_coe_iff.mpr hba).trans_le ha.ge)
    exact ⟨⟨x,hx⟩,trivial,fun r hr => ⟨lt_of_lt_of_le hbx hr,hs r⟩⟩

theorem lowerFilter_neBot (h : J.lowerEnd = ∅) : J.lowerFilter.NeBot := by
  rw [J.lowerFilter_eq_atBot h]
  infer_instance

theorem upperFilter_neBot (h : J.upperEnd = ∅) : J.upperFilter.NeBot := by
  rw [J.upperFilter_eq_atTop h]
  infer_instance

end Curvature.Time.Interval
