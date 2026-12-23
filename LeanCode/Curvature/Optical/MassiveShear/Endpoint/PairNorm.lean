import Curvature.Optical.MassiveShear.Differentiation.Fibre

/-!
# Norms of the frame components of a pair of tensors

For `st:fd116-2:endpoint` and `st:fd116-2:transverse`. The components of a trace-free screen tensor
of rank two and of a screen covector in the frame of a cut have the fibre norms of the tensors. The
factors `±i` in the pairs of the massive block do not change them.
-/

open Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Sheet

open Angular (Sphere Space)
open Massive (Covector W₂ stf stfProject)
open Sharp (X)
open Sharp.Frame (Word)

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)
    {U : (ℝ × Space) [×2]→L[ℝ] ℝ} {V : (ℝ × Space) [×1]→L[ℝ] ℝ}

theorem size_frame {r : ℕ} (A : (ℝ × Space) [×r]→L[ℝ] ℝ) :
    G.phase.size (C.Φ y) θ A ^ 2 = ∑ w : Word r, (A fun i => C.E y (w i)) ^ 2 := by
  rw [(C.screenPair y).size (p := C.Φ y) C.time (mem_univ θ),AngularGeometry.frameLength_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

/-- The components of a covector have its fibre norm. -/
theorem covector_norm_sq : ‖(C.pair U V y).ofLp.2‖ ^ 2 = G.phase.size (C.Φ y) θ V ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,C.size_frame y V]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun w => ?_).symm
  have h : (fun i => C.E y (w i)) = ![C.E y (w 0)] := word_eta (C.E y) w
  rw [h]
  change (V ![C.E y (w 0)]) ^ 2 = ‖((V ![C.E y (w 0)] : ℝ) : ℂ)‖ ^ 2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- The components of a trace-free screen tensor have its fibre norm. -/
theorem tensor_norm_sq (hs : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
    (hU : (G.phase.jet (C.Φ y) θ).stf U = U) :
    ‖(C.pair U V y).ofLp.1‖ ^ 2 = G.phase.size (C.Φ y) θ U ^ 2 := by
  rw [Submodule.coe_norm,EuclideanSpace.norm_sq_eq,C.size_frame y U]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
  have he : (fun i => C.E y (w i)) = ![C.E y (w 0),C.E y (w 1)] := by
    funext a; fin_cases a <;> rfl
  rw [he]
  have h := C.pair_tensor y (V := V) hs hU (w 0) (w 1)
  rw [← hw] at h
  change ‖(C.pair U V y).ofLp.1.val w‖ ^ 2 = _
  rw [h,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- The components of a pair have the square sum of the two fibre norms. -/
theorem pair_norm_sq (hs : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
    (hU : (G.phase.jet (C.Φ y) θ).stf U = U) : ‖C.pair U V y‖ ^ 2 =
      G.phase.size (C.Φ y) θ U ^ 2 + G.phase.size (C.Φ y) θ V ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg₂ (· + ·) (C.tensor_norm_sq y hs hU) (C.covector_norm_sq y)

theorem pair_zero_snd : (C.pair U 0 y).ofLp.2 = 0 :=
  PiLp.ext fun _ => Complex.ofReal_eq_zero.mpr rfl

theorem pair_zero_fst : (C.pair 0 V y).ofLp.1 = 0 := by
  refine Subtype.ext ?_
  change stfProject ℂ (WithLp.toLp 2 fun w =>
    (((0 : (ℝ × Space) [×2]→L[ℝ] ℝ) fun i => C.E y (w i) : ℝ) : ℂ)) = 0
  have he : (WithLp.toLp 2 fun w : Word 2 => (((0 : (ℝ × Space) [×2]→L[ℝ] ℝ)
      fun i => C.E y (w i) : ℝ) : ℂ)) = (0 : Hodge.Components ℂ 2) :=
    PiLp.ext fun w => Complex.ofReal_eq_zero.mpr rfl
  rw [he,map_zero]

private theorem phase_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : E) :
    ‖0 - Complex.I • a‖ = ‖a‖ := by
  rw [zero_sub,norm_neg,norm_smul,Complex.norm_I,one_mul]

/-- The factor `-i` of the second component does not change the norm. -/
theorem skewPair_norm : ‖C.skewPair U V y‖ = ‖C.pair U V y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  have h₁ : (C.skewPair U V y).ofLp.1 = (C.pair U V y).ofLp.1 := by
    change (C.pair U 0 y).ofLp.1 - Complex.I • (C.pair 0 V y).ofLp.1 = _
    rw [C.pair_zero_fst,smul_zero,sub_zero]
    rfl
  have h₂ : (C.skewPair U V y).ofLp.2 = 0 - Complex.I • (C.pair U V y).ofLp.2 := by
    change (C.pair U 0 y).ofLp.2 - Complex.I • (C.pair 0 V y).ofLp.2 = _
    rw [C.pair_zero_snd]
    rfl
  exact congrArg₂ (fun a b => a ^ 2 + b ^ 2) (congrArg norm h₁)
    ((congrArg norm h₂).trans (phase_norm _))

/-- The factor `-i` of the first component does not change the norm. -/
theorem imagePair_norm : ‖C.imagePair U V y‖ = ‖C.pair U V y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  have h₁ : (C.imagePair U V y).ofLp.1 = 0 - Complex.I • (C.pair U V y).ofLp.1 := by
    change (C.pair 0 V y).ofLp.1 - Complex.I • (C.pair U 0 y).ofLp.1 = _
    rw [C.pair_zero_fst]
    rfl
  have h₂ : (C.imagePair U V y).ofLp.2 = (C.pair U V y).ofLp.2 := by
    change (C.pair 0 V y).ofLp.2 - Complex.I • (C.pair U 0 y).ofLp.2 = _
    rw [C.pair_zero_snd,smul_zero,sub_zero]
    rfl
  exact congrArg₂ (fun a b => a ^ 2 + b ^ 2) ((congrArg norm h₁).trans (phase_norm _))
    (congrArg norm h₂)

end Curvature.Optical.MassiveShear.Sheet
