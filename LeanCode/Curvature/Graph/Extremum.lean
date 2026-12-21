import Curvature.Graph.ExactH.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Elliptic contractions at extrema

In `sc:graph:tangency`, a negative second derivative in a line
would make the first derivative negative just to the right of a
minimum. This contradicts the mean value theorem. For the contraction,
write the coefficient as a Gram matrix and sum over its columns.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Graph.Tangency

open Sobolev (Domain axis)
open RicciCoordinates (Mat)

private theorem second_nonnegative {q d : ℝ → ℝ} {a : ℝ}
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), q 0 ≤ q t)
    (ht : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt q (d t) t)
    (hz : d 0 = 0) (hd : HasDerivAt d a 0) : 0 ≤ a := by
  by_contra! h
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), slope d 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (gt_mem_nhds h)
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and ((hm.and ht).filter_mono nhdsWithin_le_nhds))
  obtain ⟨u,hu,hub⟩ := exists_between (mem_Ioi.mp hb)
  have hc : ContinuousOn q (Icc 0 u) := by
    intro t htu
    rcases htu.1.eq_or_lt with h₀|h₀
    · subst t
      exact ht.self_of_nhds.continuousAt.continuousWithinAt
    exact (hsub ⟨h₀,htu.2.trans_lt hub⟩).2.2.continuousAt.continuousWithinAt
  obtain ⟨t,htt,hs⟩ := exists_hasDerivAt_eq_slope q d hu hc
    (fun t h => (hsub ⟨h.1,h.2.trans hub⟩).2.2)
  have hn := (hsub ⟨htt.1,htt.2.trans hub⟩).1
  rw [slope_def_field,hz,sub_zero,sub_zero,hs] at hn
  exact hn.not_ge (div_nonneg (div_nonneg (sub_nonneg.mpr (hsub ⟨hu,hub⟩).2.1)
    (sub_nonneg.mpr hu.le)) htt.1.le)

theorem minimum_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMin f x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let L : ℝ → E := fun t => x + t • v
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have he : L 0 = x := by simp [L]
  have hc : Tendsto L (𝓝 0) (𝓝 x) := he ▸ (hL 0).continuousAt.tendsto
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (L 0) := by
    rw [he]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h₂ := (hd.hasFDerivAt.comp_hasDerivAt 0 (hL 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [Function.comp_apply,he,map_zero,add_zero] at h₂
  apply second_nonnegative (q := f ∘ L) (d := fun t => fderiv ℝ f (L t) v) _ _ _ h₂
  · rw [Function.comp_apply,he]
    exact hc.eventually hm
  · filter_upwards [hc.eventually ((hf.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).eventually
      (by simp))] with t ht
    exact (ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (hL t)
  · rw [he,hm.fderiv_eq_zero]
    rfl

open scoped MatrixOrder in
theorem contraction_nonnegative {n : ℕ} {A : Mat n} (ha : A.PosSemidef)
    {B : Domain n →L[ℝ] Domain n →L[ℝ] ℝ}
    (hb : ∀ v, 0 ≤ B v v) : 0 ≤ ∑ i, ∑ j, A i j * B (axis i) (axis j) := by
  let Q := CFC.sqrt A
  have hs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have he : Q * Q = A := (sq Q).symm.trans (CFC.sq_sqrt A ha.nonneg)
  let v (k : Fin n) : Domain n := ∑ i, Q i k • axis i
  have hh (k) : B (v k) (v k) = ∑ i, ∑ j, Q i k * Q k j * B (axis i) (axis j) := by
    unfold v
    rw [map_sum (B : Domain n →L[ℝ] Domain n →L[ℝ] ℝ),sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul (B : Domain n →L[ℝ] Domain n →L[ℝ] ℝ),smul_apply,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,smul_eq_mul,hs.apply j k,mul_assoc]
  refine (Finset.sum_nonneg (s := Finset.univ) fun k _ => hb (v k)).trans_eq ?_
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,← Matrix.mul_apply,he]

variable {A : Mat 3} {x : X} {f : X → ℝ}

theorem minimum_nonneg (ha : A.PosDef) (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMin f x) :
    0 ≤ ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) :=
  contraction_nonnegative ha.posSemidef (minimum_hessian (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hm)

theorem maximum_nonpos (ha : A.PosDef) (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) :
    (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (axis i) (axis j)) ≤ 0 := by
  have h := minimum_nonneg (f := -f) ha hf.neg hm.neg
  have he : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg
  simpa only [he,fderiv_neg,neg_apply,mul_neg,Finset.sum_neg_distrib,neg_nonneg] using h

end Curvature.Graph.Tangency
