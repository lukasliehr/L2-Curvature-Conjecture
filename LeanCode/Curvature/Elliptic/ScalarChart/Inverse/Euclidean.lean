import Curvature.Elliptic.ScalarChart.Expression
import Curvature.Elliptic.Flat.Column
import Curvature.Exterior.Interior.Cutoff.RealTest
import Curvature.Sobolev.CoordinateSobolev

/-!
# Euclidean second derivatives of real compact tests

First part of Lemma `st:preliminaries:reference-initial:inverse`. The complex estimate
applies to real functions. The gradient is controlled by the Sobolev inequality at the
exponent two and by the coordinate endpoint inequality for its square at `3/2`.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart.Inverse

open Sobolev (classicalGradient axis S₃)
open Flat (D_ofReal)

/-- The ordered array of second derivatives. -/
abbrev hess (v : Field ℝ) : Field (Hessian ℝ) := classicalGradient (classicalGradient v)

/-- The Euclidean Laplacian. -/
abbrev lap (v : Field ℝ) : Field ℝ := Elliptic.laplacian (hess v)

variable {v : Field ℝ} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)

theorem gradient_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}
    (hk : HasCompactSupport f) : HasCompactSupport (classicalGradient f) :=
  (hk.fderiv ℝ).comp_left (g := fun A : Point →L[ℝ] E => WithLp.toLp 2 fun j => A (axis j))
    (by ext; rfl)

include hv

theorem gradient_smooth : ContDiff ℝ ∞ (classicalGradient v) := DifferenceQuotient.gradient_smooth hv

theorem hess_smooth : ContDiff ℝ ∞ (hess v) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  exact ((gradient_smooth hv).fderiv_right (by simp)).clm_apply contDiff_const

theorem hess_entry (x : Point) (i j : Index) : hess v x i j = CZ.D i (CZ.D j v) x :=
  classical_hessian_entry hv x i j

theorem lap_smooth : ContDiff ℝ ∞ (lap v) := by
  have h (i : Index) : ContDiff ℝ ∞ fun x => hess v x i i := by
    simp only [hess_entry hv]
    exact CZ.D_smooth i (CZ.D_smooth i hv)
  exact ContDiff.sum fun i _ => h i

include hk

omit hv in
theorem hess_support : HasCompactSupport (hess v) := gradient_support (gradient_support hk)

omit hv in
theorem lap_support : HasCompactSupport (lap v) := by
  refine (hess_support hk).mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h
  exact hx (by simp only [lap,Elliptic.laplacian,h]; exact Finset.sum_eq_zero fun _ _ => rfl)

omit hk in
private theorem complex_entry (i j : Index) (x : Point) :
    CZ.D i (CZ.D j fun x => (v x : ℂ)) x = ((hess v x i j : ℝ) : ℂ) := by
  rw [D_ofReal hv,D_ofReal (CZ.D_smooth j hv),hess_entry hv]

omit hk in
private theorem complex_hessian (x : Point) : ‖CZ.hessian (fun x => (v x : ℂ)) x‖ = ‖hess v x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [CZ.hessian,CZ.pack_sq,complex_entry hv,Complex.norm_real,Sobolev.gradient_norm_sq]

omit hk in
private theorem complex_laplacian (x : Point) :
    ‖CZ.laplacian (fun x => (v x : ℂ)) x‖ = ‖lap v x‖ := by
  change ‖∑ i, CZ.D i (CZ.D i fun x => (v x : ℂ)) x‖ = ‖∑ i, hess v x i i‖
  simp only [complex_entry hv,← Complex.ofReal_sum,Complex.norm_real]

theorem second_derivatives {p : ℝ} (hp : 1 < p) : eLpNorm (hess v) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (CZ.C p) * eLpNorm (lap v) (ENNReal.ofReal p) volume := by
  have hs : ContDiff ℝ ∞ fun x => (v x : ℂ) := Complex.ofRealCLM.contDiff.comp hv
  have h := CZ.euclidean_W2p hp hs (hk.comp_left Complex.ofReal_zero)
  exact (eLpNorm_congr_norm_ae (.of_forall (complex_hessian hv))).symm.trans_le (h.trans_eq
    (congrArg _ (eLpNorm_congr_norm_ae (.of_forall (complex_laplacian hv)))))

theorem gradient_six : eLpNorm (classicalGradient v) 6 volume ≤
    ENNReal.ofReal S₃ * eLpNorm (hess v) 2 volume :=
  Sobolev.sobolev_three_smooth ((gradient_smooth hv).of_le (by simp)) (gradient_support hk)

theorem gradient_three : eLpNorm (classicalGradient v) 3 volume ≤
    2 * eLpNorm (hess v) (3/2) volume := by
  set G := classicalGradient v with hG
  have hs : ContDiff ℝ ∞ G := gradient_smooth hv
  have hc : HasCompactSupport G := gradient_support hk
  let w : Field ℝ := fun x => ‖G x‖ ^ 2
  have hw : ContDiff ℝ ∞ w := hs.norm_sq ℝ
  have h := Sobolev.coordinate_sobolev (hw.of_le (by simp))
    (hc.comp_left (g := fun a => ‖a‖ ^ 2) (by simp) : HasCompactSupport w)
  have he : eLpNorm w (3/2) volume = eLpNorm G 3 volume ^ 2 := by
    change eLpNorm (fun x => ‖G x‖ ^ 2) (3/2) volume = _
    have hp := eLpNorm_norm_rpow (p := 3/2) (μ := volume) G (by norm_num : (0:ℝ) < (2:ℕ))
    simp only [Real.rpow_natCast,ENNReal.rpow_natCast,ENNReal.ofReal_natCast] at hp
    rw [hp,Nat.cast_ofNat,ENNReal.div_mul_cancel (by norm_num) (by finiteness)]
  haveI : ENNReal.HolderTriple 3 (3/2) 1 := ⟨by
    rw [ENNReal.inv_div (.inl (by finiteness)) (.inl (by norm_num)),inv_one,← one_div,
      ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by finiteness)⟩
  have hj (j : Index) : eLpNorm (fun x => fderiv ℝ w x (axis j)) 1 volume ≤
      2 * eLpNorm G 3 volume * eLpNorm (hess v) (3/2) volume := by
    have hd (x : Point) : fderiv ℝ w x (axis j) = 2 * ⟪G x,hess v x j⟫ := by
      have := (hs.differentiable (by simp) x).hasFDerivAt.norm_sq
      exact (DFunLike.congr_fun this.fderiv (axis j)).trans (by simp; rfl)
    simp only [hd]
    refine eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hs.continuous.aestronglyMeasurable
      (hess_smooth hv).continuous.aestronglyMeasurable (fun a T => 2 * ⟪a,T j⟫) 2
      (.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_two]
    calc 2 * ‖⟪G x,hess v x j⟫‖ ≤ 2 * (‖G x‖ * ‖hess v x‖) := by
          gcongr
          exact (norm_inner_le_norm _ _).trans (by gcongr; exact PiLp.norm_apply_le _ j)
      _ = _ := by simp [mul_assoc]
  set a := eLpNorm G 3 volume
  set c := eLpNorm (hess v) (3/2) volume
  have ha : a ≠ ⊤ := (hs.continuous.memLp_of_hasCompactSupport hc).2.ne
  have hm : a ^ 2 ≤ 2 * a * c := by
    rw [← he]
    refine h.trans ((Finset.prod_le_prod' fun j _ =>
      ENNReal.rpow_le_rpow (hj j) (by norm_num)).trans (le_of_eq ?_))
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  by_cases hz : a = 0
  · rw [hz]
    exact zero_le
  refine (ENNReal.mul_le_mul_iff_right hz ha).mp ?_
  calc a * a = a ^ 2 := (sq a).symm
    _ ≤ 2 * a * c := hm
    _ = a * (2 * c) := by ring

end Curvature.Elliptic.ScalarChart.Inverse
