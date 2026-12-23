import Curvature.Connection.Temporal.Improvement.Source
import Curvature.ProductSlab.Sources.Entries
import Curvature.ProductSlab.Sources.LowLeaf

/-!
# The normal derivative of the spatial connection on a leaf

For Lemma `st:fd180-2:connection`. By `st:connection:TA-lemma` the independent lowered entries of
`TA` are the ones of `dA₀`, the curvature entries `𝐑(T,e_i,e_α,e_β)` and products of two entries of
`(A,A₀)`. Hölder's inequality with the exponents `(4,4,2)` bounds the products by the `L⁴` norms.
-/

open Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint)
open Connection (comm lower matrix sign sign_mul)
open DivCurl (arrayNorm)
open NormalizedPhase.Interval
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {t : ℝ}

/-- The products `a_i A₀ + ∑ R_il A_l - [A₀,A_i]` in `TA_i`, with `R_il = (A₀)^l_i - (A_i)^l_0`. -/
def rateMatrix (i : Fin 3) (z : ChartPoint) : Connection.Mat :=
  B.a i z • B.A 0 z +
    ∑ l : Fin 3, (B.A 0 z l.succ i.succ - B.A i.succ z l.succ 0) • B.A l.succ z -
      comm (B.A 0 z) (B.A i.succ z)

/-- The independent lowered entries of these products. -/
def rateProducts (a : Fin 3 × Pair) (z : ChartPoint) : ℝ :=
  lower (B.rateMatrix a.1 z) a.2.val.1 a.2.val.2

/-- The curvature entries `𝐑(T,e_i,e_α,e_β)` with `α < β`. -/
def rateCurvature (a : Fin 3 × Pair) : ChartPoint → ℝ := B.R (0,a.1.succ,a.2.val.1,a.2.val.2)

/-- The matrix identity of `st:connection:TA-lemma` in the independent lowered entries. -/
theorem rate_identity (hm : B.Maximal) (hz : z ∈ slab s) (a : Fin 3 × Pair) :
    B.dt B.pairs a z = B.d B.pairs₀ a z + B.rateCurvature a z + B.rateProducts a z := by
  obtain ⟨i,⟨⟨α,β⟩,hαβ⟩⟩ := a
  have hq := B.incl_over hz
  set q := B.over z
  have hR (l : Fin 3) : (setting hm).R i l q =
      (setting hm).A 0 q l.succ i.succ - (setting hm).A i.succ q l.succ 0 :=
    (((setting hm).temporal_structure i q).2 l).symm.trans ((setting hm).structure_eq _ _ _ _)
  have h₁ := setting_lower_D (hm := hm) q 0 i.succ α β
  have h₂ := setting_lower_D (hm := hm) q i.succ 0 α β
  have h₃ : sign α * (setting hm).F 0 i.succ q α β = B.R (0,i.succ,α,β) z := by
    rw [setting_F q (0,i.succ,α,β),hq,B.F_eq hz,← mul_assoc,sign_mul,one_mul]
  have h₄ := congrArg (fun U : Connection.Mat => lower U α β) ((setting hm).TA i q)
  rw [hq,B.e_zero hz] at h₁
  rw [hq] at h₂
  simp only [hR,setting_A,setting_a,hq] at h₄
  refine h₁.symm.trans (h₄.trans ?_)
  change sign α * _ = _
  rw [show B.d B.pairs₀ (i,⟨(α,β),hαβ⟩) z =
    fderivWithin ℝ (B.conn 0 α β) (slab s) z (B.e i.succ z) from rfl,← h₂]
  change _ = _ + B.R (0,i.succ,α,β) z + sign α * _
  rw [← h₃]
  change _ = sign α * _ + _ + _
  simp only [rateMatrix,Matrix.add_apply,Matrix.sub_apply]
  ring

/-- The products are quadratic in the entries of `(A,A₀)`. -/
theorem rateProducts_le (hz : z ∈ slab s) :
    len B.rateProducts z ≤ 270 * (len B.AA z * len B.AA z) := by
  set y := len B.AA z with hy
  have hy₀ : 0 ≤ y := len_nonneg _ _
  have hA : len B.pairs z ≤ y :=
    arrayNorm_injective (φ := Sum.inl) Sum.inl_injective fun a => B.AA a z
  have hA₀ : len B.pairs₀ z ≤ y := B.temporal_le_AA z
  have hs (α : Fin 4) : |sign α| = 1 := by
    have h : |sign α| ^ 2 = 1 := by rw [sq_abs,pow_two,sign_mul]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h
  have e₀ (α β : Fin 4) : |B.A 0 z α β| ≤ y := ((B.value_bounds hz).2.1 (α,β)).trans hA₀
  have e₁ (l : Fin 3) (α β : Fin 4) : |B.A l.succ z α β| ≤ y :=
    ((B.value_bounds hz).1 (l,α,β)).trans hA
  have ea (i : Fin 3) : |B.a i z| ≤ y :=
    (Fields.entry_le_len B.a i z).trans ((B.skew_temporal.bounds hz).1.trans hA₀)
  have hp {b c : ℝ} (hb : |b| ≤ y) (hc : |c| ≤ y) : |b * c| ≤ y * y := by
    rw [abs_mul]
    exact mul_le_mul hb hc (abs_nonneg _) hy₀
  have hm {U V : Connection.Mat} (hU : ∀ α β, |U α β| ≤ y) (hV : ∀ α β, |V α β| ≤ y)
      (α β : Fin 4) : |(U * V) α β| ≤ 4 * (y * y) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (y * y) fun k _ => hp (hU α k) (hV k β)).trans_eq ?_)
    simp
  have h (a : Fin 3 × Pair) : |B.rateProducts a z| ≤ 15 * (y * y) := by
    obtain ⟨i,⟨⟨α,β⟩,hαβ⟩⟩ := a
    change |sign α * B.rateMatrix i z α β| ≤ _
    rw [abs_mul,hs,one_mul]
    have h₁ : |B.a i z * B.A 0 z α β| ≤ y * y := hp (ea i) (e₀ α β)
    have h₂ : |∑ l : Fin 3, (B.A 0 z l.succ i.succ - B.A i.succ z l.succ 0) * B.A l.succ z α β| ≤
        6 * (y * y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (2 * (y * y)) fun l _ => ?_).trans_eq ?_)
      · have p₁ := hp (e₀ l.succ i.succ) (e₁ l α β)
        have p₂ := hp (e₁ i l.succ 0) (e₁ l α β)
        rw [sub_mul]
        exact (abs_sub _ _).trans (by linarith)
      · rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        ring
    have h₃ : |comm (B.A 0 z) (B.A i.succ z) α β| ≤ 8 * (y * y) := by
      have p₁ := hm e₀ (e₁ i) α β
      have p₂ := hm (e₁ i) e₀ α β
      change |(B.A 0 z * B.A i.succ z) α β - (B.A i.succ z * B.A 0 z) α β| ≤ _
      exact (abs_sub _ _).trans (by linarith)
    have he : B.rateMatrix i z α β = B.a i z * B.A 0 z α β +
        ∑ l : Fin 3, (B.A 0 z l.succ i.succ - B.A i.succ z l.succ 0) * B.A l.succ z α β -
          comm (B.A 0 z) (B.A i.succ z) α β := by
      simp only [rateMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,
        smul_eq_mul]
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h₃).trans ?_)
    linarith
  refine (Strategy.norm_le_sum _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun a _ => h a).trans_eq ?_)
  rw [Finset.card_univ,show Fintype.card (Fin 3 × Pair) = 18 from rfl,nsmul_eq_mul]
  push_cast
  ring

theorem rateProducts_smooth (hm : B.Maximal) (a : Fin 3 × Pair) :
    ContDiffOn ℝ ∞ (B.rateProducts a) (slab s) :=
  (((B.timeArray_smooth B.pairs_smooth a).sub (B.d_smooth B.pairs₀_smooth a)).sub
    (B.R_smooth _)).congr fun z hz => by
      have h := B.rate_identity hm hz a
      change _ = B.dt B.pairs a z - B.d B.pairs₀ a z - B.rateCurvature a z
      linarith

theorem rateCurvature_len (z : ChartPoint) : len B.rateCurvature z ≤ len B.R z := by
  refine arrayNorm_injective (φ := fun a : Fin 3 × Pair =>
    ((0:Fin 4),a.1.succ,a.2.val.1,a.2.val.2)) (fun a b h => ?_) fun a => B.R a z
  simp only [Prod.mk.injEq,true_and] at h
  exact Prod.ext (Fin.succ_injective _ h.1) (Subtype.ext (Prod.ext h.2.1 h.2.2))

/-- `‖TA‖₂ ≤ ‖dA₀‖₂ + ‖𝐑‖₂ + 270 (‖A‖₄ + ‖A₀‖₄)²` on every leaf, the two caps included. -/
theorem rate_leaf (hm : B.Maximal) (ht : t ∈ Icc 0 s) :
    B.leafSize t 2 (B.dt B.pairs) ≤ B.leafSize t 2 (B.d B.pairs₀) + B.leafSize t 2 B.R +
      ENNReal.ofReal 270 * (B.leafSize t 4 B.pairs + B.leafSize t 4 B.pairs₀) ^ 2 := by
  have hA : BorelArray s B.pairs := .of_continuous fun i => (B.pairs_smooth i).continuousOn
  have hA₀ : BorelArray s B.pairs₀ := .of_continuous fun i => (B.pairs₀_smooth i).continuousOn
  have hAA : BorelArray s B.AA := .of_continuous fun i => (B.AA_smooth i).continuousOn
  have h₁ : B.leafSize t 2 B.rateCurvature ≤ B.leafSize t 2 B.R :=
    Fields.leafSize_mono ht fun y _ => B.rateCurvature_len y
  have h₂ : B.leafSize t 2 B.rateProducts ≤
      ENNReal.ofReal 270 * (B.leafSize t 4 B.pairs + B.leafSize t 4 B.pairs₀) ^ 2 := by
    have e₁ : B.leafSize t 2 B.rateProducts ≤
        ENNReal.ofReal 270 * B.leafSize t 2 (Fields.tensorArray B.AA B.AA) :=
      Fields.leafSize_scale ht (by norm_num) fun y hy =>
        (B.rateProducts_le hy).trans_eq (by rw [Fields.len_tensorArray])
    have e₂ : B.leafSize t 2 (Fields.tensorArray B.AA B.AA) ≤
        B.leafSize t 4 B.AA * B.leafSize t 4 B.AA :=
      Fields.leafSize_product hAA hAA ht (fun y _ => (Fields.len_tensorArray y).le) (by
        rw [← two_mul,show (4:ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul])
    have e₃ : B.leafSize t 4 B.AA ≤ B.leafSize t 4 B.pairs + B.leafSize t 4 B.pairs₀ :=
      Fields.leafSize_elim hA hA₀ ht (by norm_num)
    refine e₁.trans (mul_le_mul_right (e₂.trans ?_) _)
    rw [sq]
    exact mul_le_mul' e₃ e₃
  let Q : Fin 3 → Fin 3 × Pair → ChartPoint → ℝ := ![B.d B.pairs₀,B.rateCurvature,B.rateProducts]
  have h := Fields.leafSize_sum (B := B.toFields) (Q := Q) (W := B.dt B.pairs) (z := 2) (t := t)
    (fun j => .of_continuous fun a => ?_) ht (fun y hy => ?_) one_le_two
  · rw [Fin.sum_univ_three] at h
    exact h.trans (add_le_add (add_le_add le_rfl h₁) h₂)
  · fin_cases j
    exacts [(B.d_smooth B.pairs₀_smooth a).continuousOn,(B.R_smooth _).continuousOn,
      (B.rateProducts_smooth hm a).continuousOn]
  · rw [Fin.sum_univ_three]
    have he : (fun a => B.dt B.pairs a y) = ((fun a => B.d B.pairs₀ a y) +
        fun a => B.rateCurvature a y) + fun a => B.rateProducts a y :=
      funext fun a => B.rate_identity hm hy a
    refine (congrArg arrayNorm he).trans_le ((DivCurl.arrayNorm_add _ _).trans ?_)
    exact add_le_add (DivCurl.arrayNorm_add _ _) le_rfl

end Curvature.Optical.Lapse.Framed
