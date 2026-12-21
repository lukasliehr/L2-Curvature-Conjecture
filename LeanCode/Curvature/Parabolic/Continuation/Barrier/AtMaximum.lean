import Curvature.Parabolic.Continuation.Barrier.Constants
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Comparison at an attained positive maximum

Lemma `st:zero-strip:barrier`. The time test uses strictly earlier
times within the closed interval. The spatial tests apply to the
entire slice, including points beyond the auxiliary compact cylinder.
-/

open Filter Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Barrier
open Sobolev (axis)
open Graph (Plane Label hessian)

theorem time_test {a t b d : ℝ} {f : ℝ → ℝ} (ha : a < t) (hb : t ≤ b)
    (hd : HasDerivWithinAt f d (Icc a b) t) (hm : ∀ s ∈ Icc a b, f s ≤ f t) :
    0 ≤ d := by
  have he := hd.mono (show Ioo a t ⊆ Icc a b from fun _ hs =>
    ⟨hs.1.le,hs.2.le.trans hb⟩)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioo a t)).mp he
  rw [nhdsWithin_Ioo_eq_nhdsLT ha] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  rw [slope_comm]
  exact (slope_nonneg_iff_of_le hs.2.le).mpr (hm s ⟨hs.1.le,hs.2.le.trans hb⟩)

private theorem plane_bound (u : Plane) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ i, |u i| ≤ L) : ‖u‖ ≤ 2 * L := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg (u i)) (by rw [Real.norm_eq_abs]; exact hu i : ‖u i‖ ≤ L)
      2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg L]

private theorem matrix_bound {A : RicciCoordinates.Mat 2} {K L : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i j, |A i j| ≤ K) (f : Fin 2 → Fin 2 → ℝ)
    (hf : ∀ i j, |f i j| ≤ L) :
    (∑ i, ∑ j, A i j * f i j) ≤ 4 * (K * L) := by
  have he (i j) : A i j * f i j ≤ K * L :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (ha i j) (hf i j) (abs_nonneg _) hK)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

variable {w : Label → ℝ} {t c : ℝ} {z : Plane → ℝ} {y : Plane}

theorem space_test (hw : ContDiff ℝ 2 (fun x => w (t,x))) (hz : ContDiff ℝ 2 z)
    (hm : ∀ x, c * w (t,x) - z x ≤ c * w (t,y) - z y)
    {A : RicciCoordinates.Mat 2} (hA : A.PosDef) {K L : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i j, |A i j| ≤ K) (hz' : Relative L z) (hp : 0 ≤ L * z y) :
    |c| * ‖Graph.slope w (t,y)‖ ≤ 2 * (L * z y) ∧
    c * (∑ i, ∑ j, A i j * hessian w (t,y) i j) ≤ 4 * (K * (L * z y)) := by
  let f := fun x => c * w (t,x) - z x
  have hf : ContDiff ℝ 2 f := (contDiff_const.mul hw).sub hz
  have hl : IsLocalMax f y := Eventually.of_forall hm
  constructor
  · rw [← Real.norm_eq_abs,← norm_smul]
    apply plane_bound _ hp
    intro i
    have he : partialAt i f y = 0 := Maximum.first_zero hl i
    have hd := hw.differentiable (by simp)
    dsimp only [f] at he
    rw [partial_sub (hd.const_mul c) (hz.differentiable (by simp)),
      partial_scale hd] at he
    dsimp only at he
    rw [PiLp.smul_apply,smul_eq_mul,slope_entry hw,sub_eq_zero.mp he]
    exact hz'.first i y
  · have hc := Maximum.contraction hf.contDiffAt hl hA.posSemidef
    have he (i j) : A i j * Maximum.second f y i j =
        c * (A i j * hessian w (t,y) i j) - A i j * partialAt i (partialAt j z) y := by
      rw [Maximum.second_eq hf.contDiffAt,hessian_entry hw]
      change A i j * partialAt i (partialAt j f) y = _
      dsimp only [f]
      rw [double_sub_scale hw hz]
      ring
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum] at hc
    exact (sub_nonpos.mp hc).trans
      (matrix_bound hK ha _ (fun i j => hz'.second i j y))

end Curvature.Parabolic.Continuation.Barrier
