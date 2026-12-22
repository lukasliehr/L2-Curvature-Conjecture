import Curvature.Elliptic.ReferenceChart.Classes
import Curvature.Measure.FiniteNorms
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The interval of exponents between two and six

For `st:fd038-2:products` retain the maximum of the two norms in the
pointwise estimate on each class. The inclusion operator on the
intersection with the sum norm is a contraction. All three classes
have the same representative almost everywhere.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

variable {s : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E]

private theorem interpolation_weight (hs : s ∈ Ioo (2:ℝ≥0∞) 6) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (1-θ) / 2 + ENNReal.ofReal θ / 6 = s⁻¹ := by
  have hn := ENNReal.inv_ne_top.mpr ((by norm_num : (0:ℝ≥0∞) < 2).trans hs.1).ne'
  have ha := (ENNReal.toReal_lt_toReal hn (by norm_num)).mpr (ENNReal.inv_lt_inv.mpr hs.1)
  have hb := (ENNReal.toReal_lt_toReal (by norm_num) hn).mpr (ENNReal.inv_lt_inv.mpr hs.2)
  norm_num at ha hb
  let θ := 3 * (1/2 - (s⁻¹).toReal)
  have ht : θ ∈ Ioo (0:ℝ) 1 := by
    unfold θ
    constructor <;> norm_num <;> linarith
  refine ⟨θ,ht,(ENNReal.toReal_eq_toReal_iff' (by finiteness) hn).mp ?_⟩
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div,ENNReal.toReal_div,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2.le),ENNReal.toReal_ofReal ht.1.le,
    ENNReal.toReal_ofNat,ENNReal.toReal_ofNat]
  unfold θ
  ring

theorem interpolate (hs : s ∈ Icc (2:ℝ≥0∞) 6) {f : Field E}
    (h₂ : MemLp f 2 volume) (h₆ : MemLp f 6 volume) :
    ∃ h : MemLp f s volume, ‖h.toLp f‖ ≤ max ‖h₂.toLp f‖ ‖h₆.toLp f‖ := by
  rcases hs.1.eq_or_lt with h|ha
  · subst s; exact ⟨h₂,le_max_left _ _⟩
  rcases hs.2.eq_or_lt with h|hb
  · subst s; exact ⟨h₆,le_max_right _ _⟩
  obtain ⟨θ,hθ,he⟩ := interpolation_weight ⟨ha,hb⟩
  obtain ⟨h,hh⟩ := FiniteNorms.interpolation hθ he h₂ h₆
  have h₀ := sub_nonneg.mpr hθ.2.le
  let N := max ‖h₂.toLp f‖ ‖h₆.toLp f‖
  have hn : 0 ≤ N := le_max_of_le_left (norm_nonneg _)
  refine ⟨h,hh.trans (le_trans (b := N^(1-θ) * N^θ) ?_ ?_)⟩
  · exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) h₀)
      (Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) hθ.1.le)
      (by positivity) (Real.rpow_nonneg hn _)
  rw [← Real.rpow_add_of_nonneg hn h₀ hθ.1.le,sub_add_cancel,Real.rpow_one]

variable [NormedSpace ℝ E]

def Intersection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (WithLp 1 (L 2 E × L 6 E)) where
  carrier := {u | (u.fst : Field E) =ᵐ[volume] u.snd}
  zero_mem' := (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  add_mem' {u v} hu hv := by
    change (u.fst : Field E) =ᵐ[volume] u.snd at hu
    change (v.fst : Field E) =ᵐ[volume] v.snd at hv
    exact (Lp.coeFn_add u.fst v.fst).trans ((hu.add hv).trans (Lp.coeFn_add u.snd v.snd).symm)
  smul_mem' a u hu := by
    change (u.fst : Field E) =ᵐ[volume] u.snd at hu
    exact (Lp.coeFn_smul a u.fst).trans ((hu.const_smul a).trans (Lp.coeFn_smul a u.snd).symm)

namespace Intersection

theorem agree (u : Intersection E) : (u.val.fst : Field E) =ᵐ[volume] u.val.snd := u.property

def ofMem {f : Field E} (h₂ : MemLp f 2 volume) (h₆ : MemLp f 6 volume) : Intersection E :=
  ⟨WithLp.toLp 1 (h₂.toLp f,h₆.toLp f),h₂.coeFn_toLp.trans h₆.coeFn_toLp.symm⟩

theorem norm_eq (u : Intersection E) : ‖u‖ = ‖u.val.fst‖ + ‖u.val.snd‖ :=
  WithLp.prod_norm_eq_of_L1 _

theorem member (hs : s ∈ Icc (2:ℝ≥0∞) 6) (u : Intersection E) :
    ∃ v : L s E, ⇑v =ᵐ[volume] u.val.fst ∧ ‖v‖ ≤ max ‖u.val.fst‖ ‖u.val.snd‖ := by
  have hh := (Lp.memLp u.val.snd).ae_eq (agree u).symm
  obtain ⟨hm,hb⟩ := interpolate hs (Lp.memLp u.val.fst) hh
  have he : hh.toLp _ = u.val.snd := Lp.ext (hh.coeFn_toLp.trans (agree u))
  rw [he,Lp.toLp_coeFn] at hb
  exact ⟨hm.toLp _,hm.coeFn_toLp,hb⟩

theorem inclusion [Fact (1 ≤ s)] (hs : s ∈ Icc (2:ℝ≥0∞) 6) :
    ∃ T : Intersection E →L[ℝ] L s E, ‖T‖ ≤ 1 ∧ Function.Injective T ∧
      ∀ u, ⇑(T u) =ᵐ[volume] u.val.fst ∧ ‖T u‖ ≤ max ‖u.val.fst‖ ‖u.val.snd‖ := by
  choose v hv hb using member (E := E) hs
  let M : Intersection E →ₗ[ℝ] L s E :=
    { toFun := v
      map_add' u w := Lp.ext ((hv (u+w)).trans ((Lp.coeFn_add u.val.fst w.val.fst).trans
        (((hv u).add (hv w)).symm.trans (Lp.coeFn_add _ _).symm)))
      map_smul' a u := Lp.ext ((hv (a • u)).trans ((Lp.coeFn_smul a u.val.fst).trans
        (((hv u).const_smul a).symm.trans (Lp.coeFn_smul _ _).symm))) }
  have hn (u) : ‖M u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul,norm_eq]
    exact (hb u).trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  refine ⟨M.mkContinuous 1 hn,M.mkContinuous_norm_le zero_le_one hn,?_,fun u => ⟨hv u,hb u⟩⟩
  intro u w he
  change v u = v w at he
  have hh := hv u
  rw [he] at hh
  have ha := hh.symm.trans (hv w)
  have hd := (agree u).symm.trans (ha.trans (agree w))
  exact Subtype.ext ((WithLp.equiv _ _).injective (Prod.ext (Lp.ext ha) (Lp.ext hd)))

end Intersection
end Curvature.Elliptic.ReferenceChart
