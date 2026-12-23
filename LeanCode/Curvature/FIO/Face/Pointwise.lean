import Curvature.FIO.Face.Source
import Curvature.Optical.HessianProjection.Canonical

/-!
# Pointwise comparison of the face coefficients

For `st:p1-source:derivative`, step 1. In an adapted frame `|k|² = |k_P|² + 2|k₁|² + k(N,N)²`, hence
`|χ+k_P| ≤ |χ|+|k|` and `|∇N| ≤ |χ|+2|k|+|ζ|`. For a lapse `n ≥ 1/2` one has `|∇log n| ≤ 2|∇n|`.
A function is a screen tensor of rank zero, whose section derivative is `d_Pf` and whose derivative
along a vector `Y` is `Yf`.
-/

open Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Dispersive.Rays (joint_scalar scalar)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (Adapted BufferSlab exists_adapted ordinaryLength ordinaryLength_nonneg
  secondForm spatial)

section Lengths
variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ : Sphere)

/-- The length `|∇_NN|` of the derivative of the unit normal along itself. -/
def turnLength (p : ℝ × Space) : ℝ := D.length p (Canonical.alpha P p θ)

/-- The length `|χ+k_P|` in the two screen slots. -/
def thetaLength (p : ℝ × Space) : ℝ :=
  P.size p θ (two ((P.jet p θ).chi + (P.jet p θ).eta))

theorem turnLength_nonneg (p : ℝ × Space) : 0 ≤ turnLength P θ p := Real.sqrt_nonneg _

theorem thetaLength_nonneg (p : ℝ × Space) : 0 ≤ thetaLength P θ p := P.size_nonneg _

variable {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- `|k|² = |k_P|² + 2|k₁|² + k(N,N)²`. -/
theorem second_form_sq : ordinaryLength P θ .k p ^ 2 = ordinaryLength P θ .kP p ^ 2 +
    2 * ordinaryLength P θ .kappa p ^ 2 + (P.jet p θ).delta ^ 2 := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hL := P.laws hp (mem_univ θ)
  have hk (X Y : ℝ × Space) : secondForm D p X Y = (P.jet p θ).k (spatial X) (spatial Y) := rfl
  have h₁ : D.metric p (D.T p) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).1
  have h₂ : D.metric p (D.T p) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).1
  have s₁ : (P.jet p θ).k (b 1) (P.N p θ) = (P.jet p θ).k (P.N p θ) (b 1) := hL.k_symm h₁ hL.TN
  have s₂ : (P.jet p θ).k (b 2) (P.N p θ) = (P.jet p θ).k (P.N p θ) (b 2) := hL.k_symm h₂ hL.TN
  have f₁ : (P.jet p θ).proj (b 1) = b 1 := hb.fix_one hp
  have f₂ : (P.jet p θ).proj (b 2) = b 2 := hb.fix_two hp
  have h := hb.two_sq hp (secondForm D p)
  have h₃ : spatial (P.N p θ) = P.N p θ := Prod.ext rfl rfl
  simp only [Fin.sum_univ_four,hk,hb.spatial_zero,hb.spatial_one hp,hb.spatial_two hp,
    map_zero,zero_apply,hb.normal,h₃,s₁,s₂] at h
  have e₁ := hb.screen_two hp (P.jet p θ).eta
  have e₂ : P.size p θ (one (P.jet p θ).kappa) ^ 2 =
      (P.jet p θ).k (P.N p θ) (b 1) ^ 2 + (P.jet p θ).k (P.N p θ) (b 2) ^ 2 := by
    rw [hb.screen_one hp,Jet.kappa_apply,Jet.kappa_apply,f₁,f₂]
    rfl
  simp only [Jet.eta_apply,f₁,f₂] at e₁
  have e₃ : (P.jet p θ).delta = (P.jet p θ).k (P.N p θ) (P.N p θ) := rfl
  change PhaseSlab.size D p (two (secondForm D p)) ^ 2 = P.size p θ (two (P.jet p θ).eta) ^ 2 +
    2 * P.size p θ (one (P.jet p θ).kappa) ^ 2 + _
  rw [h,e₁,e₂,e₃]
  ring

/-- `|k_P| ≤ |k|`. -/
theorem kP_le : ordinaryLength P θ .kP p ≤ ordinaryLength P θ .k p := by
  refine le_of_sq_le_sq ?_ (ordinaryLength_nonneg P θ .k p)
  nlinarith [second_form_sq P θ hp,sq_nonneg (ordinaryLength P θ .kappa p),
    sq_nonneg (P.jet p θ).delta]

/-- `|k₁| ≤ |k|`. -/
theorem kappa_le : ordinaryLength P θ .kappa p ≤ ordinaryLength P θ .k p := by
  refine le_of_sq_le_sq ?_ (ordinaryLength_nonneg P θ .k p)
  nlinarith [second_form_sq P θ hp,sq_nonneg (ordinaryLength P θ .kappa p),
    sq_nonneg (P.jet p θ).delta,sq_nonneg (ordinaryLength P θ .kP p)]

/-- `|χ+k_P| ≤ |χ|+|k|`. -/
theorem thetaLength_le : thetaLength P θ p ≤
    ordinaryLength P θ .chi p + ordinaryLength P θ .k p := by
  rw [thetaLength,map_add]
  exact (P.size_add _ _).trans (add_le_add le_rfl (kP_le P θ hp))

/-- `|∇N| ≤ |χ|+2|k|+|ζ|`. -/
theorem gradN_le_coefficients : ordinaryLength P θ .gradN p ≤ ordinaryLength P θ .chi p +
    2 * ordinaryLength P θ .k p + ordinaryLength P θ .zeta p := by
  have h : ordinaryLength P θ .gradN p ≤ ordinaryLength P θ .chi p + ordinaryLength P θ .kP p +
      (ordinaryLength P θ .kappa p + ordinaryLength P θ .zeta p) := Buffer.gradN_le P θ hp
  linarith [kP_le P θ hp,kappa_le P θ hp]

/-- `|∇log n| ≤ 2|∇n|` for `n ≥ 1/2`. -/
theorem acc_le (hn : 1/2 ≤ D.n p) :
    ordinaryLength P θ .acc p ≤ 2 * D.length p (D.grad p D.n) := by
  have hpos : 0 < D.n p := lt_of_lt_of_le (by norm_num) hn
  have h : HasFDerivAt (fun x => D.n (p.1,x)) (fderiv ℝ (fun x => D.n (p.1,x)) p.2) p.2 :=
    slice_derivative (f := D.n) D.smooth_lapse hp
  have h₁ : D.grad p P.logn = (D.n p)⁻¹ • D.grad p D.n := by
    rw [grad_of_slice (D := D) (f := P.logn) (h.log hpos.ne'),map_smul,PhaseSlab.grad_eq]
  change D.length p (D.grad p P.logn) ≤ _
  rw [h₁,PhaseSlab.length_smul,abs_of_pos (inv_pos.mpr hpos)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact (inv_anti₀ (by norm_num) hn).trans_eq (by norm_num)

end Lengths

section Scalars
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) {f : ℝ × Space → Sphere → ℝ} {p : ℝ × Space}

local notation "Jt" => Time.Domain.closedInterval B.pos

/-- The length of a tensor of rank zero. -/
theorem size_rank_zero (a : ℝ) : B.phase.size p θ (scalar (ℝ × Space) a) = |a| := by
  rw [PositivePhase.size,frameLength_eq,Fintype.sum_unique,Real.sqrt_sq_eq_abs]
  rfl

variable (hf : B.phase.JointFunction f) (hp : p.1 ∈ Icc 0 S)
include hf hp

/-- The projected derivative of a function along a vector. -/
theorem DP_rank_zero (Y : ℝ × Space) :
    B.phase.DP θ (fun q => scalar (ℝ × Space) (f q θ)) p Y =
      scalar (ℝ × Space) (diff Jt (fun q => f q θ) p Y) := by
  refine ContinuousMultilinearMap.ext fun m => ?_
  have h₀ : (fun q => AngularGeometry.pull (B.phase.proj q θ) (scalar (ℝ × Space) (f q θ))) =
      fun q => scalar (ℝ × Space) (f q θ) := funext fun q =>
    ContinuousMultilinearMap.ext fun m => rfl
  have h := B.slab.eval_rule (joint_tensorSmooth B θ (joint_scalar hf)) (Y := Fin.elim0)
    (fun i => i.elim0) hp Y
  rw [Fintype.sum_empty,add_zero] at h
  change B.slab.covT p (fun q => AngularGeometry.pull (B.phase.proj q θ)
    (scalar (ℝ × Space) (f q θ))) Y (fun i => B.phase.proj p θ (m i)) = _
  have e : (fun i => B.phase.proj p θ (m i)) =
      fun i : Fin 0 => (Fin.elim0 i : ℝ × Space → ℝ × Space) p := funext fun i => i.elim0
  rw [h₀,e]
  exact h.symm

/-- The section derivative of a function is its screen differential. -/
theorem nabla_rank_zero : B.phase.nabla θ (fun q => scalar (ℝ × Space) (f q θ)) p =
    one (B.phase.gradP θ (fun q => f q θ) p) := by
  refine ContinuousMultilinearMap.ext fun m => ?_
  rw [PositivePhase.nabla_apply,DP_rank_zero B θ hf hp]
  rfl

end Scalars
end Curvature.FIO.Face
