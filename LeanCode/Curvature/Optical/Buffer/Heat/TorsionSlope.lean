import Curvature.Optical.Buffer.Angular.FixedRecord
import Curvature.Optical.Buffer.Angular.JointArrays
import Curvature.Optical.Buffer.Angular.ShearDerivatives

/-!
# Pointwise bounds for the cut torsion in the prepared frame

For `st:a19-angular-heat:one-forms`. The functions are `f_i = ιζ(E_i)`, where ζ is extended by zero
on T and on the normal. The rule for screen tensors on spatial fields bounds the differential on a
section by `|∇̸ζ| + |ζ|(|𝒜|+|∇N|+|∇ι|)`. At a fixed point ι and `E_i` do not depend on the angle,
and the frame is orthonormal, so that `|d_ωf_i| ≤ |d_ωζ|`.
-/

open Finset IsManifold Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Dispersive (angularD)
open FixedFace (turnObserver)
open MassiveShear (screen_tensor zeta_screen DP_pull)
open PhaseSlab (planeBasis)
open Slab (side)

section Slice

variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D} {θ : Sphere}
    {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- The values of a covector on spatial vectors of length one. -/
theorem zeta_value_le (F : SliceFrame D) (i : Fin 3) :
    |(P.jet p θ).zeta ((0:ℝ),F.E i p)| ≤ ordinaryLength P θ .zeta p := by
  have h := tensor_le hp ((screen_tensor (zeta_screen P) (mem_univ θ)).screen p hp)
    fun _ : Fin 1 => ((0:ℝ),F.E i p)
  refine h.trans_eq ?_
  rw [prod_eq_one fun a _ => F.length_one hp i,mul_one]
  rfl

variable {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b)
include hb

/-- The derivative of a component of the torsion along a unit vector tangent to the slice. -/
theorem Adapted.torsion_rate_le (F : SliceFrame D) {k : Fin 4} (hk : spatial (b k) = b k)
    (i : Fin 3) : |diff J (fun q => (P.jet q θ).zeta ((0:ℝ),F.E i q)) p (b k)| ≤
      P.size p θ (P.DP θ (fun q => one (P.jet q θ).zeta) p (b k)) +
        P.size p θ (one (P.jet p θ).zeta) *
          (SliceFrame.size F.spatial p + turnObserver D p (gradN P θ p)) := by
  have hT := screen_tensor (zeta_screen P) (mem_univ θ)
  have h : diff J (fun q => (P.jet q θ).zeta ((0:ℝ),F.E i q)) p (b k) = _ :=
    spatial_rule hT (Y := fun _ : Fin 1 => F.E i) (fun _ => F.smooth i) hp (b k)
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (tensor_le hp (DP_pull hp (mem_univ θ) _ _) _).trans_eq ?_
    rw [prod_eq_one fun a _ => F.length_one hp i,mul_one]
  · rw [Fin.sum_univ_one]
    refine (tensor_le hp (hT.screen p hp) _).trans
      (mul_le_mul_of_nonneg_left ?_ (P.size_nonneg _))
    rw [Fin.prod_univ_one,Function.update_self]
    exact hb.frame_turn_le hp F hk i

/-- A spatial vector of an adapted basis has length one in the slice. -/
theorem Adapted.length_axis {k : Fin 4} (hk : spatial (b k) = b k) : D.length p (b k).2 = 1 := by
  rw [← PhaseSlab.vsize_slice D hp,show ((0:ℝ),(b k).2) = b k from hk,PhaseSlab.vsize,
    show PhaseSlab.observer D p (b k) (b k) = 1 from (hb.ortho k k).trans (if_pos rfl),
    Real.sqrt_one]

/-- The derivative of a smooth function along a spatial vector of an adapted basis. -/
theorem Adapted.slope_axis {k : Fin 4} (hk : spatial (b k) = b k) {g : ℝ × Space → ℝ}
    (hg : ContDiffOn ℝ ∞ g (side J.carrier Space)) :
    |diff J g p (b k)| ≤ D.length p (D.grad p g) := by
  have h : diff J g p (b k) = D.slice p (D.grad p g) (b k).2 := by
    conv_lhs => rw [show b k = ((0:ℝ),(b k).2) from hk.symm]
    exact (PhaseSlab.diff_slice (function_of_contDiff hg) hp D (b k).2).trans
      (D.grad_pair hp g (b k).2).symm
  rw [h]
  refine (slice_abs_le hp _ _).trans_eq ?_
  rw [hb.length_axis hp hk,mul_one]

omit hb in
/-- `|d_P(gζ(E_i))| ≤ 2(|∇̸ζ| + |ζ|(|𝒜|+|∇N|+|∇g|))` for a function g with values in `[-1,1]`. -/
theorem torsion_slope_le (F : SliceFrame D) (i : Fin 3) {g : ℝ × Space → ℝ}
    (hg : ContDiffOn ℝ ∞ g (side J.carrier Space)) (h₀ : |g p| ≤ 1) {M : ℝ}
    (hM : D.length p (D.grad p g) ≤ M) :
    P.size p θ (one (P.gradP θ (fun q => g q * (P.jet q θ).zeta ((0:ℝ),F.E i q)) p)) ≤
      2 * (ordinaryLength P θ .nablaZeta p + ordinaryLength P θ .zeta p *
        (SliceFrame.size F.spatial p + ordinaryLength P θ .gradN p + M)) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  let e : ℝ × Space → ℝ := fun q => (P.jet q θ).zeta ((0:ℝ),F.E i q)
  have hs : ContDiffOn ℝ ∞ e (side J.carrier Space) :=
    function_contDiff (spatial_value_smooth (screen_tensor (zeta_screen P) (mem_univ θ)).smooth
      (Y := fun _ : Fin 1 => F.E i) fun _ => F.smooth i)
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  set N := ordinaryLength P θ .nablaZeta p + ordinaryLength P θ .zeta p *
    (SliceFrame.size F.spatial p + ordinaryLength P θ .gradN p + M) with hN
  have hn (m : OrdinaryLength) := ordinaryLength_nonneg P θ m p
  have hA : 0 ≤ SliceFrame.size F.spatial p := Real.sqrt_nonneg _
  have hM₀ : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hd (X : ℝ × Space) : diff J (fun q => g q * e q) p X =
      g p * diff J e p X + e p * diff J g p X := by
    rw [diff_space,diff_space,diff_space,fderivWithin_fun_mul (side_unique J p hq)
      ((hg p hq).differentiableWithinAt (by simp)) ((hs p hq).differentiableWithinAt (by simp))]
    rfl
  have hr {k : Fin 4} (hk : spatial (b k) = b k) (hX : P.proj p θ (b k) = b k)
      (hu : D.metric p (b k) (b k) = 1) : |diff J (fun q => g q * e q) p (b k)| ≤ N := by
    have h₁ : |diff J e p (b k)| ≤ _ := hb.torsion_rate_le hp F hk i
    have h₂ : P.size p θ (P.DP θ (fun q => one (P.jet q θ).zeta) p (b k)) ≤
        ordinaryLength P θ .nablaZeta p := by
      refine (hb.pair.nabla_le hp (mem_univ θ) hX _).trans_eq ?_
      rw [hu,Real.sqrt_one,one_mul]
      rfl
    have h₃ : |diff J g p (b k)| ≤ M := (hb.slope_axis hp hk hg).trans hM
    have h₄ : |e p| ≤ ordinaryLength P θ .zeta p := zeta_value_le hp F i
    rw [hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc _ ≤ 1 * (ordinaryLength P θ .nablaZeta p + ordinaryLength P θ .zeta p *
          (SliceFrame.size F.spatial p + ordinaryLength P θ .gradN p)) +
            ordinaryLength P θ .zeta p * M :=
          add_le_add (mul_le_mul h₀ (h₁.trans (add_le_add h₂ le_rfl)) (abs_nonneg _) zero_le_one)
            (mul_le_mul h₄ h₃ (abs_nonneg _) (hn _))
      _ = N := by rw [hN]; ring
  have g₁ := hr (hb.spatial_one hp) (hb.fix_one hp) (hb.pair.pair 0 0)
  have g₂ := hr (hb.spatial_two hp) (hb.fix_two hp) (hb.pair.pair 1 1)
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans g₁
  refine (sq_le_sq₀ (P.size_nonneg _) (mul_nonneg zero_le_two hN₀)).mp ?_
  have e₁ : P.gradP θ (fun q => g q * e q) p (b 1) = diff J (fun q => g q * e q) p (b 1) :=
    congrArg (diff J (fun q => g q * e q) p) (hb.fix_one hp)
  have e₂ : P.gradP θ (fun q => g q * e q) p (b 2) = diff J (fun q => g q * e q) p (b 2) :=
    congrArg (diff J (fun q => g q * e q) p) (hb.fix_two hp)
  refine (hb.screen_one hp (P.gradP θ (fun q => g q * e q) p)).trans_le ?_
  rw [e₁,e₂]
  have k₁ := pow_le_pow_left₀ (abs_nonneg _) g₁ 2
  have k₂ := pow_le_pow_left₀ (abs_nonneg _) g₂ 2
  rw [sq_abs] at k₁ k₂
  nlinarith [sq_nonneg N]

end Slice

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) (F : SliceFrame B.slab) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S)
include hp

/-- `|α| ≤ Σ_i|α(E_i)|` for a covector which vanishes on T. -/
theorem size_one_sum {α : Chart.Lin (ℝ × Space) ℝ} (h : α (B.slab.T p) = 0) :
    PhaseSlab.size B.slab p (one α) ≤ ∑ i, |α ((0:ℝ),F.E i p)| := by
  refine (sq_le_sq₀ (PhaseSlab.size_nonneg _ _) (sum_nonneg fun _ _ => abs_nonneg _)).mp ?_
  rw [F.size_one_sq hp h]
  calc _ = ∑ i, |α ((0:ℝ),F.E i p)| ^ 2 := sum_congr rfl fun i _ => (sq_abs _).symm
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-- The torsion vanishes on T. -/
theorem zeta_time (θ : Sphere) : (B.phase.jet p θ).zeta (B.slab.T p) = 0 :=
  ((B.phase.laws hp (mem_univ θ)).zeta_proj (B.slab.T p)).symm.trans
    (by rw [show (B.phase.jet p θ).proj (B.slab.T p) = 0 from
      (B.phase.laws hp (mem_univ θ)).proj_T,map_zero])

/-- `|d_ω(aζ(E_i))| ≤ |a||d_ωζ|` at a fixed point of the slab. -/
theorem torsion_turn_le (f : Face) (a : ℝ) (i : Fin 3) :
    ‖angularD (fun ν => a * (B.phase.jet p ν).zeta ((0:ℝ),F.E i p)) f.θ‖ ≤
      |a| * √(∑ j, f.turnZeta B (planeBasis f.θ j) p ^ 2) := by
  have hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,Chart.Lin (ℝ × Space) ℝ) ∞
      (fun ν => (B.phase.jet p ν).zeta) f.θ :=
    PhaseSlab.jet_smooth hp (φ := Jet.zeta) LocalOptics.smooth_zeta
  let L : Chart.Lin (ℝ × Space) ℝ →L[ℝ] ℝ :=
    a • (ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),F.E i p) : Chart.Lin (ℝ × Space) ℝ →L[ℝ] ℝ)
  have hL (v : planeAt f.θ) :
      angularD (fun ν => a * (B.phase.jet p ν).zeta ((0:ℝ),F.E i p)) f.θ v =
        a * f.dzeta B p v ((0:ℝ),F.E i p) := PhaseSlab.angularD_clm L hz v
  have hv (v : planeAt f.θ) : |f.dzeta B p v ((0:ℝ),F.E i p)| ≤ f.turnZeta B v p := by
    have h := F.size_one_sq hp (f.turn_time B v hp 0).2.2
    refine abs_le_of_sq_le_sq ?_ (PhaseSlab.size_nonneg _ _)
    rw [Face.turnZeta,h]
    exact single_le_sum (f := fun j => f.dzeta B p v ((0:ℝ),F.E j p) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  refine (opNorm_le_columns (planeBasis f.θ) _).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [hL,Real.norm_eq_abs,abs_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv _) 2) (sq_nonneg _)

end BufferSlab

end Curvature.Optical.Buffer
