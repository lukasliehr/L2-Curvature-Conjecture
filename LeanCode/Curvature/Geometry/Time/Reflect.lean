import Curvature.Geometry.Time.Filters

/-!
# Reversing time on a curve domain

For `st:classical-assembly:setting`, the negative interval has the
opposite order and the same topology. Negation interchanges the two
endpoints, their attainment, and the two restricted real filters.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Time

def Interval.reflect (J : Interval) : Interval where
  carrier := {x : ℝ | -x ∈ J.carrier}
  connected := ordConnected_def.mpr fun _ hx _ hy _ hz =>
    J.connected.out hy hx ⟨neg_le_neg hz.2,neg_le_neg hz.1⟩

namespace Domain

variable (J : Domain)

def reflect : Domain where
  toInterval := J.toInterval.reflect
  proper := by
    obtain ⟨x,hx,y,hy,hxy⟩ := J.proper
    exact ⟨-y,show - -y ∈ J.carrier by rwa [neg_neg],
      -x,show - -x ∈ J.carrier by rwa [neg_neg],neg_lt_neg hxy⟩

@[simp] theorem mem_reflect (x : ℝ) : x ∈ J.reflect.carrier ↔ -x ∈ J.carrier := Iff.rfl

def neg (s : J) : J.reflect := ⟨-s.val,by simp⟩
def negNeg (s : J.reflect) : J := ⟨-s.val,s.property⟩

@[simp] theorem neg_val (s : J) : (J.neg s).val = -s.val := rfl
@[simp] theorem negNeg_val (s : J.reflect) : (J.negNeg s).val = -s.val := rfl
@[simp] theorem neg_negNeg (s : J.reflect) : J.neg (J.negNeg s) = s :=
  Subtype.ext (neg_neg s.val)
@[simp] theorem negNeg_neg (s : J) : J.negNeg (J.neg s) = s :=
  Subtype.ext (neg_neg s.val)

def reverse : J ≃o (↥J.reflect.carrier)ᵒᵈ where
  toFun := J.neg
  invFun := J.negNeg
  left_inv := J.negNeg_neg
  right_inv := J.neg_negNeg
  map_rel_iff' := by
    intro a b
    change -b.val ≤ -a.val ↔ a.val ≤ b.val
    exact neg_le_neg_iff

def reverseHomeomorph : J ≃ₜ J.reflect where
  toFun := J.neg
  invFun := J.negNeg
  left_inv := J.negNeg_neg
  right_inv := J.neg_negNeg
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

@[simp] theorem reflect_lower : J.reflect.lower = -J.upper := by
  refine le_antisymm (EReal.le_neg.mpr (sSup_le ?_)) (le_sInf ?_)
  · rintro _ ⟨x,hx,rfl⟩
    rw [EReal.le_neg,← EReal.coe_neg]
    exact J.reflect.lower_le (J.neg ⟨x,hx⟩).property
  · rintro _ ⟨x,hx,rfl⟩
    rw [EReal.neg_le,← EReal.coe_neg]
    exact J.le_upper (show -x ∈ J.carrier from hx)

@[simp] theorem reflect_upper : J.reflect.upper = -J.lower := by
  refine le_antisymm (sSup_le ?_) (EReal.neg_le.mpr (le_sInf ?_))
  · rintro _ ⟨x,hx,rfl⟩
    rw [EReal.le_neg,← EReal.coe_neg]
    exact J.lower_le (show -x ∈ J.carrier from hx)
  · rintro _ ⟨x,hx,rfl⟩
    rw [EReal.neg_le,← EReal.coe_neg]
    exact J.reflect.le_upper (J.neg ⟨x,hx⟩).property

@[simp] theorem neg_mem_lowerEnd (s : J) : J.neg s ∈ J.reflect.lowerEnd ↔ s ∈ J.upperEnd := by
  change ((-s.val : ℝ) : EReal) = J.reflect.lower ↔ (s.val : EReal) = J.upper
  rw [EReal.coe_neg,J.reflect_lower,neg_inj]

@[simp] theorem neg_mem_upperEnd (s : J) : J.neg s ∈ J.reflect.upperEnd ↔ s ∈ J.lowerEnd := by
  change ((-s.val : ℝ) : EReal) = J.reflect.upper ↔ (s.val : EReal) = J.lower
  rw [EReal.coe_neg,J.reflect_upper,neg_inj]

@[simp] theorem negNeg_mem_lowerEnd (s : J.reflect) :
    J.negNeg s ∈ J.lowerEnd ↔ s ∈ J.reflect.upperEnd := by
  rw [← J.neg_mem_upperEnd,J.neg_negNeg]

@[simp] theorem negNeg_mem_upperEnd (s : J.reflect) :
    J.negNeg s ∈ J.upperEnd ↔ s ∈ J.reflect.lowerEnd := by
  rw [← J.neg_mem_lowerEnd,J.neg_negNeg]

@[simp] theorem reflect_lowerEnd_empty : J.reflect.lowerEnd = ∅ ↔ J.upperEnd = ∅ := by
  rw [eq_empty_iff_forall_notMem,eq_empty_iff_forall_notMem]
  exact ⟨fun h s hs => h (J.neg s) ((J.neg_mem_lowerEnd s).mpr hs),
    fun h s hs => h (J.negNeg s) ((J.negNeg_mem_upperEnd s).mpr hs)⟩

@[simp] theorem reflect_upperEnd_empty : J.reflect.upperEnd = ∅ ↔ J.lowerEnd = ∅ := by
  rw [eq_empty_iff_forall_notMem,eq_empty_iff_forall_notMem]
  exact ⟨fun h s hs => h (J.neg s) ((J.neg_mem_upperEnd s).mpr hs),
    fun h s hs => h (J.negNeg s) ((J.negNeg_mem_lowerEnd s).mpr hs)⟩

theorem map_neg_atTop : map J.neg atTop = atBot := by
  simpa only [atTop,atBot,Ici,Iic] using! J.reverse.map_atTop
theorem map_neg_atBot : map J.neg atBot = atTop := by
  simpa only [atTop,atBot,Ici,Iic] using! J.reverse.map_atBot
theorem map_negNeg_atTop : map J.negNeg atTop = atBot := by
  simpa only [atTop,atBot,Ici,Iic] using! J.reverse.symm.map_atBot
theorem map_negNeg_atBot : map J.negNeg atBot = atTop := by
  simpa only [atTop,atBot,Ici,Iic] using! J.reverse.symm.map_atTop

private theorem comap_right (x : ℝ) : comap Neg.neg (𝓝[>] x) = 𝓝[<] (-x) := by
  have hn : comap Neg.neg (𝓝 x) = 𝓝 (-x) := (Homeomorph.neg ℝ).comap_nhds_eq x
  have hp : Neg.neg ⁻¹' Ioi x = Iio (-x) := by ext; simp
  rw [nhdsWithin,nhdsWithin,comap_inf,comap_principal,hn,hp]

private theorem comap_left (x : ℝ) : comap Neg.neg (𝓝[<] x) = 𝓝[>] (-x) := by
  have hn : comap Neg.neg (𝓝 x) = 𝓝 (-x) := (Homeomorph.neg ℝ).comap_nhds_eq x
  have hp : Neg.neg ⁻¹' Iio x = Ioi (-x) := by ext; simp
  rw [nhdsWithin,nhdsWithin,comap_inf,comap_principal,hn,hp]

private theorem map_neg_comap (f : Filter ℝ) :
    map J.neg (comap J.coord f) = comap J.reflect.coord (comap Neg.neg f) := by
  rw [map_eq_comap_of_inverse (funext J.neg_negNeg) (funext J.negNeg_neg),
    comap_comap,comap_comap]
  rfl

theorem map_neg_lowerFilter : map J.neg J.lowerFilter = J.reflect.upperFilter := by
  by_cases hb : J.lower = ⊥
  · rw [J.lowerFilter_of_bot hb,J.map_neg_comap,comap_neg_atBot,
      J.reflect.upperFilter_of_top (J.reflect_upper.trans (EReal.neg_eq_top_iff.mpr hb))]
  let a := J.lower.toReal
  have ha : J.lower = a := (EReal.coe_toReal J.lower_ne_top hb).symm
  have hr : J.reflect.upper = (-a : ℝ) := by rw [J.reflect_upper,ha,EReal.coe_neg]
  rw [J.lowerFilter_of_finite ha,J.map_neg_comap,comap_right,J.reflect.upperFilter_of_finite hr]

theorem map_neg_upperFilter : map J.neg J.upperFilter = J.reflect.lowerFilter := by
  by_cases ht : J.upper = ⊤
  · rw [J.upperFilter_of_top ht,J.map_neg_comap,comap_neg_atTop,
      J.reflect.lowerFilter_of_bot (J.reflect_lower.trans (EReal.neg_eq_bot_iff.mpr ht))]
  let a := J.upper.toReal
  have ha : J.upper = a := (EReal.coe_toReal ht J.upper_ne_bot).symm
  have hr : J.reflect.lower = (-a : ℝ) := by rw [J.reflect_lower,ha,EReal.coe_neg]
  rw [J.upperFilter_of_finite ha,J.map_neg_comap,comap_left,J.reflect.lowerFilter_of_finite hr]

theorem map_negNeg_lowerFilter : map J.negNeg J.reflect.lowerFilter = J.upperFilter := by
  rw [← J.map_neg_upperFilter,map_map,show J.negNeg ∘ J.neg = id from funext J.negNeg_neg,map_id]

theorem map_negNeg_upperFilter : map J.negNeg J.reflect.upperFilter = J.lowerFilter := by
  rw [← J.map_neg_lowerFilter,map_map,show J.negNeg ∘ J.neg = id from funext J.negNeg_neg,map_id]

end Domain
end Curvature.Time
