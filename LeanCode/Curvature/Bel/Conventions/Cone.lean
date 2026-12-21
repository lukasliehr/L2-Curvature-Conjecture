import Curvature.DivCurl.Vacuum.Basic
import Curvature.Geometry.ObserverTensor

/-!
# Timelike components

Definition 19.1 (`st:bel:conventions`), (C2) and Lemma 19.3
(`st:fm021-1:observer-frame`). The time orientation represented by
local reference fields selects a connected component of the timelike cone.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {T : TangentSpace I p}

theorem unit_reference (o : DivCurl.TimeOrientation I g) (p : M) :
    ∃ T : TangentSpace I p, g p T T = -1 ∧
      ∀ X, o.future p X ↔ Timelike g X ∧ g p X T < 0 := by
  obtain ⟨_,S,_,hp,_,href⟩ := o.local_reference p
  obtain ⟨hs,he⟩ := href p hp
  change g p (S p) (S p) < 0 at hs
  let r := Real.sqrt (-g p (S p) (S p))
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  have hr₂ : r ^ 2 = -g p (S p) (S p) := Real.sq_sqrt (neg_nonneg.mpr hs.le)
  refine ⟨r⁻¹ • S p,?_,fun X => ?_⟩
  · rw [map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
      inv_pow,hr₂,inv_neg,neg_mul,inv_mul_cancel₀ hs.ne]
  · rw [he,map_smul,smul_eq_mul,inv_mul_lt_iff₀ hr,mul_zero]

variable [FiniteDimensional ℝ E] (hg : IsLorentzian I g)

include hg

omit [IsManifold I ∞ M] in
theorem timelike_pair_ne (ht : g p T T = -1) {X : TangentSpace I p}
    (hx : Timelike g X) : g p T X ≠ 0 := by
  intro he
  have hn : X ≠ 0 := by rintro rfl; simp [Timelike] at hx
  have hp := hg.observer_positive ht hn
  rw [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply,hg.symm p X T,he,mul_zero,add_zero] at hp
  exact hp.not_ge (le_of_lt hx)

omit [IsManifold I ∞ M] in
/-- The segment from the unit reference to a timelike vector with
negative pairing consists entirely of timelike vectors. -/
theorem timelike_component (ht : g p T T = -1) :
    connectedComponentIn {X : TangentSpace I p | Timelike g X} T =
      {X : TangentSpace I p | Timelike g X ∧ g p X T < 0} := by
  let C := {X : TangentSpace I p | Timelike g X}
  have ht' : T ∈ C := ht.trans_lt neg_one_lt_zero
  apply Set.Subset.antisymm
  · intro X hX
    refine ⟨connectedComponentIn_subset C T hX,?_⟩
    rw [hg.symm]
    exact isPreconnected_connectedComponentIn.gt_of_ne (g p T).continuous.continuousOn
      (fun _ hx => timelike_pair_ne hg ht (connectedComponentIn_subset C T hx))
      ⟨T,mem_connectedComponentIn ht',ht'⟩ hX
  rintro X ⟨hx,he⟩
  let f (t : ℝ) := t • T + (1 - t) • X
  have h₀ : f 0 = X := by simp [f]
  have h₁ : f 1 = T := by simp [f]
  have hC : f '' Icc 0 1 ⊆ C := by
    rintro _ ⟨t,⟨hat,hbt⟩,rfl⟩
    have hc := sub_nonneg.mpr hbt
    rcases hat.eq_or_lt with h | h
    · rw [← h,h₀]; exact hx
    have ha : g p T (f t) < 0 := by
      unfold f
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hg.symm p T X]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h ht')
        (mul_nonpos_of_nonneg_of_nonpos hc he.le)
    have hb : g p X (f t) < 0 := by
      unfold f
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h he)
        (mul_nonpos_of_nonneg_of_nonpos hc (le_of_lt hx))
    change g p (t • T + (1 - t) • X) (f t) < 0
    rw [map_add (g p),map_smul (g p),map_smul (g p),add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h ha)
      (mul_nonpos_of_nonneg_of_nonpos hc hb.le)
  have hf : Continuous f := by unfold f; fun_prop
  exact (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
    ⟨1,right_mem_Icc.mpr zero_le_one,h₁⟩ hC ⟨0,left_mem_Icc.mpr zero_le_one,h₀⟩

theorem future_component (o : DivCurl.TimeOrientation I g) (p : M) :
    ∃ T : TangentSpace I p, g p T T = -1 ∧ o.future p T ∧
      {X | o.future p X} = connectedComponentIn {X : TangentSpace I p | Timelike g X} T := by
  obtain ⟨T,ht,he⟩ := unit_reference o p
  have ht' : g p T T < 0 := ht.trans_lt neg_one_lt_zero
  exact ⟨T,ht,(he T).mpr ⟨ht',ht'⟩,(Set.ext he).trans (timelike_component hg ht).symm⟩

end Curvature.Bel
