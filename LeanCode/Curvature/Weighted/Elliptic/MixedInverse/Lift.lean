import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Restricting a linear equivalence to two graph norms

For Lemmas 16.39 and 28.18, both graphs project injectively onto
the finite-extra-norm part of their base space. The two projections
need not use the inherited norms for their first summands. In
particular the central source can use the physical weighted L² norm.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Weighted.Elliptic.MixedInverse

structure Graph (E U : Type*) [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup U] [Module ℝ U] where
  read : U →ₗ[ℝ] E
  size : E → ℝ≥0∞
  extra : E → ℝ≥0∞
  injective : Function.Injective read
  lift : ∀ x, extra x < ⊤ → ∃ u, read u = x
  norm : ∀ u, ‖u‖ₑ = size (read u) + extra (read u)

variable {E F U V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup U] [Module ℝ U] [NormedAddCommGroup V] [Module ℝ V]

private theorem transfer {a b c d K H : ℝ≥0∞}
    (hs : c ≤ K * a) (he : d ≤ H * (b + a)) :
    c + d ≤ (K + H) * (a + b) := by
  rw [add_mul,add_comm a b]
  exact add_le_add (hs.trans (mul_le_mul_right le_add_self _)) he

private theorem reverse {a b c d K H : ℝ≥0∞}
    (hs : a ≤ K * c) (he : b ≤ H * (d + a)) :
    a + b ≤ ((1+H)*K + H) * (c+d) := by
  calc
    _ ≤ K*c + H*(d + K*c) := add_le_add hs (he.trans (mul_le_mul_right (add_le_add le_rfl hs) _))
    _ = (1+H)*K*c + H*d := by ring
    _ ≤ _ := by
      rw [add_mul ((1+H)*K) H]
      exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)

omit [Module ℝ U] [Module ℝ V] in
private theorem convert_bound {u : U} {v : V} {K : ℝ≥0∞} (hk : K < ⊤)
    (h : ‖u‖ₑ ≤ K * ‖v‖ₑ) : ‖u‖ ≤ K.toReal * ‖v‖ := by
  simpa only [ENNReal.toReal_mul,toReal_enorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hk.ne enorm_ne_top) h

theorem lift_equiv (A : Graph E U) (B : Graph F V) (L : E ≃ₗ[ℝ] F)
    {K C H : ℝ≥0∞} (hk : K < ⊤) (hc : C < ⊤) (hh : H < ⊤)
    (hF : ∀ x, B.size (L x) ≤ K * A.size x)
    (hI : ∀ y, A.size (L.symm y) ≤ C * B.size y)
    (hE : ∀ x, A.extra x ≤ H * (B.extra (L x) + A.size x) ∧
      B.extra (L x) ≤ H * (A.extra x + A.size x)) :
    ∃ T : U ≃L[ℝ] V, (∀ x, B.read (T x) = L (A.read x)) ∧
      ∀ y, ‖T.symm y‖ ≤ ((1+H.toReal)*C.toReal+H.toReal) * ‖y‖ := by
  have hf (x : U) : ∃ y : V, B.read y = L (A.read x) := by
    refine B.lift _ ((hE _).2.trans_lt (ENNReal.mul_lt_top hh ?_))
    rw [add_comm,← A.norm]
    exact enorm_lt_top
  choose t ht using hf
  let T : U →ₗ[ℝ] V := {
    toFun := t
    map_add' x y := B.injective (by rw [ht,map_add,map_add,map_add,ht,ht])
    map_smul' c x := B.injective (by simp only [ht,map_smul,RingHom.id_apply]) }
  have hi : Function.Injective T := by
    intro x y he
    exact A.injective (L.injective (((ht x).symm.trans (congrArg B.read he)).trans (ht y)))
  have hs : Function.Surjective T := by
    intro y
    have hu := (hE (L.symm (B.read y))).1
    rw [L.apply_symm_apply] at hu
    have hfin := ENNReal.add_lt_top.mp ((B.norm y).symm.trans_lt enorm_lt_top)
    obtain ⟨x,hx⟩ := A.lift _ (hu.trans_lt (ENNReal.mul_lt_top hh
      (ENNReal.add_lt_top.mpr ⟨hfin.2,(hI _).trans_lt (ENNReal.mul_lt_top hc hfin.1)⟩)))
    exact ⟨x,B.injective ((ht x).trans (by rw [hx,L.apply_symm_apply]))⟩
  let e := LinearEquiv.ofBijective T ⟨hi,hs⟩
  have he (x : U) : B.read (e x) = L (A.read x) := ht x
  have ha (x) : ‖e x‖ ≤ (K+H).toReal * ‖x‖ := by
    refine convert_bound (ENNReal.add_lt_top.mpr ⟨hk,hh⟩) ?_
    rw [A.norm,B.norm,he]
    exact transfer (hF _) (hE _).2
  have hb (y) : ‖e.symm y‖ ≤ ((1+H.toReal)*C.toReal+H.toReal) * ‖y‖ := by
    have hv := he (e.symm y)
    rw [e.apply_symm_apply] at hv
    have hl := hI (B.read y)
    rw [hv,L.symm_apply_apply,← hv] at hl
    have hd := (hE (A.read (e.symm y))).1
    rw [← hv] at hd
    have hm : ‖e.symm y‖ₑ ≤ ((1+H)*C+H) * ‖y‖ₑ := by
      rw [A.norm,B.norm]
      exact reverse hl hd
    have hn := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hh⟩
    have hn' := ENNReal.mul_lt_top hn hc
    simpa only [ENNReal.toReal_add hn'.ne hh.ne,ENNReal.toReal_mul,
      ENNReal.toReal_add ENNReal.one_ne_top hh.ne,ENNReal.toReal_one] using
      convert_bound (ENNReal.add_lt_top.mpr ⟨hn',hh⟩) hm
  exact ⟨e.toContinuousLinearEquivOfBounds _ _ ha hb,he,hb⟩

end Curvature.Weighted.Elliptic.MixedInverse
