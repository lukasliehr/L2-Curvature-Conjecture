import Curvature.Coulomb.Restart.NormalizedFrame
import Curvature.Coulomb.Restart.Overlap.LeafPairing

/-!
# Two Coulomb frames of small connection on a leaf

For Corollary `st:coulomb-restart:smooth-family:overlap`. Let `B` and `F` be smooth orthonormal
frames of a complete leaf with (S) and (E), whose external rotational connections `P` and `Q` are
divergence-free and belong to `L²` and `L³`. The matrix `R_{ab} = g(B_a,F_b)` satisfies
`dR = RQ - PR`. If `R - 1` belongs to `L⁶` and `C_S(‖P‖₃ + ‖Q‖₃) < 1`, then `F = B`. In fact
`‖dR‖₂² = ∫ ⟨(R-1)Q - P(R-1),dR⟩ ≤ (‖P‖₃ + ‖Q‖₃)‖R-1‖₆‖dR‖₂ ≤ C_S(‖P‖₃ + ‖Q‖₃)‖dR‖₂²`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)

/-- The matrix `R_{ab} = g(B_a,F_b)` of a frame `F` in a frame `B`. -/
def relative (g : BilinearField I X) (B F : Fin 3 → X → X) (x : X) : Mat₃ :=
  Matrix.of fun a b => g x (B a x) (F b x)

theorem relative_apply (g : BilinearField I X) (B F : Fin 3 → X → X) (x : X) (a b : Fin 3) :
    relative g B F x a b = g x (B a x) (F b x) := rfl

variable {g : BilinearField I X} (hg : IsRiemannian I g) {B F : Fin 3 → X → X}

include hg

theorem relative_smooth (hB : Frame g B) (hF : Frame g F) : ContDiff ℝ ∞ (relative g B F) :=
  smooth_matrix.mpr fun a b => contMDiff_iff_contDiff.mp
    (contMDiffOn_univ.mp (pairing_smooth hg (hB.smooth a) (hF.smooth b)))

theorem rotated_relative (hB : Frame g B) : rotatedFrame B (relative g B F) = F := by
  funext b x
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hB.expand x (F b x)).symm
  exact congrArg (· • B k x) (hg.symm x (B k x) (F b x))

theorem relative_orthogonal (hB : Frame g B) (hF : Frame g F) (x : X) :
    (relative g B F x).transpose * relative g B F x = 1 := by
  ext a b
  have h := congrArg (fun v : TangentSpace I x => g x v (F b x)) (hB.expand x (F a x))
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← hF.orthonormal x a b]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h.symm
  exact congrArg (· * g x (B k x) (F b x)) (hg.symm x (B k x) (F a x))

/-- The equation `dR = RQ - PR` of the relative rotation. -/
theorem relative_deriv (hB : Frame g B) (hF : Frame g F) (x : X) (v : Fin 1 → X) :
    fderiv ℝ (relative g B F) x (v 0) =
      relative g B F x * rotational hg.toSmoothMetric F x v -
        rotational hg.toSmoothMetric B x v * relative g B F x := by
  have hr := relative_orthogonal hg hB hF
  have h := rotational_rotated hg hB (relative_smooth hg hB hF) hr x v
  rw [rotated_relative hg hB] at h
  have hi : relative g B F x * (relative g B F x)⁻¹ = 1 := by
    rw [Matrix.inv_eq_left_inv (hr x)]
    exact mul_eq_one_comm.mp (hr x)
  rw [h, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hi, one_mul, one_mul]
  exact (add_sub_cancel_left _ _).symm

/-- The difference `R - 1`. -/
def defect (g : BilinearField I X) (B F : Fin 3 → X → X) (x : X) : Mat₃ := relative g B F x - 1

omit hg in
theorem defect_apply (x : X) : defect g B F x = relative g B F x - 1 := rfl

theorem defect_smooth (hB : Frame g B) (hF : Frame g F) : ContDiff ℝ ∞ (defect g B F) :=
  (relative_smooth hg hB hF).sub contDiff_const

theorem defect_differential (hB : Frame g B) (hF : Frame g F) :
    differential (defect g B F) = leftProduct (relative g B F) (rotational hg.toSmoothMetric F) -
      rightProduct (rotational hg.toSmoothMetric B) (relative g B F) := by
  funext x
  refine MultilinearMap.ext fun v => ?_
  have h : mvfderiv I (defect g B F) x (v 0) = fderiv ℝ (relative g B F) x (v 0) := by
    have h₁ : fderiv ℝ (fun y => relative g B F y - (1 : Mat₃)) x =
        fderiv ℝ (relative g B F) x := fderiv_sub_const _
    rw [mvfderiv, mfderiv_eq_fderiv]
    exact DFunLike.congr_fun h₁ (v 0)
  exact h.trans (relative_deriv hg hB hF x v)

/-- The part of `dR` which is linear in `R - 1`. -/
def quadratic (P Q : Field X Mat₃ 1) (Z : X → Mat₃) : Field X Mat₃ 1 :=
  leftProduct Z Q - rightProduct P Z

theorem defect_split (hB : Frame g B) (hF : Frame g F) : differential (defect g B F) =
    (rotational hg.toSmoothMetric F - rotational hg.toSmoothMetric B) +
      quadratic (rotational hg.toSmoothMetric B) (rotational hg.toSmoothMetric F)
        (defect g B F) := by
  rw [defect_differential hg hB hF]
  funext x
  refine MultilinearMap.ext fun v => ?_
  change relative g B F x * rotational hg.toSmoothMetric F x v -
      rotational hg.toSmoothMetric B x v * relative g B F x =
    rotational hg.toSmoothMetric F x v - rotational hg.toSmoothMetric B x v +
      ((relative g B F x - 1) * rotational hg.toSmoothMetric F x v -
        rotational hg.toSmoothMetric B x v * (relative g B F x - 1))
  rw [sub_mul, mul_sub, one_mul, mul_one]
  abel

theorem defect_length (hB : Frame g B) (hF : Frame g F) (x : X) :
    length hg (differential (defect g B F)) x ≤
      length hg (rotational hg.toSmoothMetric F) x +
        length hg (rotational hg.toSmoothMetric B) x := by
  rw [defect_differential hg hB hF]
  have hr := relative_orthogonal hg hB hF x
  exact (length_sub_le hg _ _ x).trans
    (add_le_add (length_leftRotation hg hr _) (length_rightRotation hg hr _))

theorem quadratic_norm (P Q : Field X Mat₃ 1) {Z : X → Mat₃} (hP : Mem hg 3 P) (hQ : Mem hg 3 Q)
    (hZ : MemLp Z 6 (volumeMeasure hg)) :
    eLpNorm (length hg (quadratic P Q Z)) 2 (volumeMeasure hg) ≤
      (eLpNorm (length hg P) 3 (volumeMeasure hg) + eLpNorm (length hg Q) 3 (volumeMeasure hg)) *
        eLpNorm Z 6 (volumeMeasure hg) := by
  have hz := hZ.1.norm
  have h₁ := holder_three_six hQ.memLp.1 hz
  have h₂ := holder_three_six hP.memLp.1 hz
  rw [eLpNorm_norm] at h₁ h₂
  have h : eLpNorm (length hg (quadratic P Q Z)) 2 (volumeMeasure hg) ≤
      eLpNorm ((fun x => length hg Q x * ‖Z x‖) + fun x => length hg P x * ‖Z x‖) 2
        (volumeMeasure hg) := eLpNorm_mono_real fun x => by
    rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
    refine (length_sub_le hg _ _ x).trans (add_le_add ?_ ?_)
    · exact (length_leftProduct hg Z Q x).trans_eq (mul_comm _ _)
    · exact (length_rightProduct hg Z P x).trans_eq (mul_comm _ _)
  refine h.trans ((eLpNorm_add_le (hQ.memLp.1.mul hz) (hP.memLp.1.mul hz) one_le_two).trans ?_)
  rw [add_mul, add_comm]
  exact add_le_add h₂ h₁

/-- Two Coulomb frames of small connection on a leaf agree if `R - 1` belongs to `L⁶`. -/
theorem leaf_unique {C C' : ℝ} (hs : IsSlice hg) (hS : IsSobolev hg C) (hE : IsExhausted hg C')
    (hB : Frame g B) (hF : Frame g F)
    (hP₂ : Mem hg 2 (rotational hg.toSmoothMetric B))
    (hQ₂ : Mem hg 2 (rotational hg.toSmoothMetric F))
    (hP₃ : Mem hg 3 (rotational hg.toSmoothMetric B))
    (hQ₃ : Mem hg 3 (rotational hg.toSmoothMetric F))
    (hP : ∀ w : Tests X Mat₃, divergence hg (rotational hg.toSmoothMetric B) w = 0)
    (hQ : ∀ w : Tests X Mat₃, divergence hg (rotational hg.toSmoothMetric F) w = 0)
    (hZ : eLpNorm (defect g B F) 6 (volumeMeasure hg) < ⊤)
    (h : C * (size hg 3 (rotational hg.toSmoothMetric B) +
      size hg 3 (rotational hg.toSmoothMetric F)) < 1) : F = B := by
  set P := rotational hg.toSmoothMetric B with hPd
  set Q := rotational hg.toSmoothMetric F with hQd
  set Z := defect g B F with hZd
  have hZs : ContDiff ℝ ∞ Z := defect_smooth hg hB hF
  have hZ₆ : MemLp Z 6 (volumeMeasure hg) := ⟨hZs.continuous.aestronglyMeasurable, hZ⟩
  have hdf : eLpNorm (length hg (differential Z)) 2 (volumeMeasure hg) < ⊤ := by
    refine (eLpNorm_mono_real (g := length hg Q + length hg P) fun x => ?_).trans_lt
      ((eLpNorm_add_le hQ₂.memLp.1 hP₂.memLp.1 one_le_two).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hQ₂.finite, hP₂.finite⟩))
    rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
    exact defect_length hg hB hF x
  have hD : Mem hg 2 (differential Z) :=
    Restart.mem_of_smooth (smooth_differential hg.toSmoothMetric hZs.contMDiff) hdf
  have hN₂ := quadratic_norm hg P Q hP₃ hQ₃ hZ₆
  have hG : Mem hg 2 (Q - P) := mem_sub hg one_le_two hQ₂ hP₂
  have hN : Mem hg 2 (quadratic P Q Z) := by
    have he : quadratic P Q Z = differential Z - (Q - P) := by
      rw [hZd, defect_split hg hB hF]
      exact (add_sub_cancel_left _ _).symm
    rw [he]
    exact mem_sub hg one_le_two hD hG
  -- the linear part does not contribute
  have hd (w : Tests X Mat₃) : divergence hg (Q - P) w = 0 := by
    have hw : Mem hg 2 (differential w.val) := (test_mem hg w).differential
    have h₁ := hQ w
    have h₂ := hP w
    rw [divergence, neg_eq_zero] at h₁ h₂ ⊢
    rw [integral_congr_ae (.of_forall fun x => pair_sub_left hg Q P _ x),
      integral_sub (pair_integral hg hQ₂ hw).1 (pair_integral hg hP₂ hw).1, h₁, h₂, sub_zero]
  have h₀ := pair_differential_zero hs hE hG hd hZs.contMDiff hZ hdf
  have hs₂ : size hg 2 (differential Z) ^ 2 =
      ∫ x, pair hg (quadratic P Q Z) (differential Z) x ∂volumeMeasure hg := by
    have he : ∫ x, pair hg (quadratic P Q Z) (differential Z) x ∂volumeMeasure hg =
        (∫ x, pair hg (differential Z) (differential Z) x ∂volumeMeasure hg) -
          ∫ x, pair hg (Q - P) (differential Z) x ∂volumeMeasure hg := by
      rw [← integral_sub (pair_integral hg hD hD).1 (pair_integral hg hG hD).1]
      refine integral_congr_ae (.of_forall fun x => ?_)
      refine Eq.trans ?_ (pair_sub_left hg (differential Z) (Q - P) (differential Z) x)
      refine congrArg (fun U : Field X Mat₃ 1 => pair hg U (differential Z) x) ?_
      rw [hZd, defect_split hg hB hF]
      exact (add_sub_cancel_left _ _).symm
    rw [he, h₀, sub_zero, size_sq hg hD.memLp]
    exact integral_congr_ae (.of_forall fun x =>
      (Sequence.Bundle.pair_self hg (differential Z) x).symm)
  have hs₃ : size hg 2 (differential Z) ^ 2 ≤
      size hg 2 (quadratic P Q Z) * size hg 2 (differential Z) := by
    rw [hs₂]
    exact (le_abs_self _).trans (pair_integral hg hN hD).2
  -- the Sobolev inequality
  have hS₆ := sobolev_function hS hs (Or.inr ⟨rfl, C', hE⟩) hZs.contMDiff hZ hdf
  have hz₁ : (eLpNorm Z 6 (volumeMeasure hg)).toReal ≤ C * size hg 2 (differential Z) := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdf.ne) hS₆
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS.1] at hh
  have hn₁ : size hg 2 (quadratic P Q Z) ≤
      (size hg 3 P + size hg 3 Q) * (eLpNorm Z 6 (volumeMeasure hg)).toReal := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.add_ne_top.mpr ⟨hP₃.finite.ne, hQ₃.finite.ne⟩) hZ.ne) hN₂
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add hP₃.finite.ne hQ₃.finite.ne] at hh
  have hp₀ : 0 ≤ size hg 3 P + size hg 3 Q := add_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg
  have hd₀ : 0 ≤ size hg 2 (differential Z) := ENNReal.toReal_nonneg
  have hD₀ : size hg 2 (differential Z) = 0 := by
    have h₁ : size hg 2 (differential Z) ^ 2 ≤
        C * (size hg 3 P + size hg 3 Q) * size hg 2 (differential Z) ^ 2 := by
      refine hs₃.trans ((mul_le_mul_of_nonneg_right (hn₁.trans
        (mul_le_mul_of_nonneg_left hz₁ hp₀)) hd₀).trans_eq ?_)
      ring
    have h₂ := sq_nonneg (size hg 2 (differential Z))
    have h₃ : size hg 2 (differential Z) ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp h₃
  have hz₂ : eLpNorm Z 6 (volumeMeasure hg) = 0 := by
    rw [hD₀, mul_zero] at hz₁
    exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hz₁ ENNReal.toReal_nonneg)).resolve_right
      hZ.ne
  haveI : (volumeMeasure hg).IsOpenPosMeasure :=
    (hg.open_volume (EuclideanSpace.basisFun (Fin 3) ℝ)).2
  rw [← eLpNorm_norm] at hz₂
  have hz₃ : (fun x => ‖Z x‖) = 0 :=
    (hZs.continuous.norm.ae_eq_iff_eq (volumeMeasure hg) continuous_zero).mp
      ((eLpNorm_eq_zero_iff hZ₆.1.norm (by norm_num)).mp hz₂)
  have hr : relative g B F = fun _ => 1 :=
    funext fun x => sub_eq_zero.mp (norm_eq_zero.mp (congrFun hz₃ x))
  rw [← rotated_relative (F := F) hg hB, hr]
  funext b x
  refine (Finset.sum_eq_single b (fun a _ ha => ?_)
    fun hb => (hb (Finset.mem_univ b)).elim).trans ?_
  · exact (congrArg (· • B a x) (Matrix.one_apply_ne ha)).trans (zero_smul ℝ _)
  · exact (congrArg (· • B b x) (Matrix.one_apply_eq b)).trans (one_smul ℝ _)

end Curvature.Coulomb.Overlap
