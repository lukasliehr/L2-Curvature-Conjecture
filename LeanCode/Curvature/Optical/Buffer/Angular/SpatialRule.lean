import Curvature.Optical.Buffer.Angular.FirstAngular
import Curvature.Optical.Buffer.Angular.TraceSplit

/-!
# Screen tensors on spatial frame fields

For `st:fd115-1:shear-derivatives` and `st:a19-angular-heat:one-forms`. For a spatial field Y the
projection is `ΠY = Y - g(Y,N)N`, and the derivative of the coefficient of N disappears after a
second projection. Hence `X(T(Y)) = (D_X^PT)(Y) + Σ_i T(…,𝐃_XY_i - g(Y_i,N)𝐃_XN,…)` for a screen
tensor T. A screen tensor sees the spatial parts of its arguments only, and Cauchy's inequality in
an orthonormal screen pair bounds its values by `|T| ∏_i|Y_i|`.
-/

open Finset IsManifold Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form Lin)
open Function (update)
open PhaseSlab (observer vsize)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- `𝐃_X(aY) = X(a)Y + a𝐃_XY`. -/
theorem cov_smul_space {a : ℝ × Space → ℝ} {Y : ℝ × Space → ℝ × Space}
    (ha : ContDiffOn ℝ ∞ a (side J.carrier Space)) (hY : SmoothVector J Y) {p : ℝ × Space}
    (hp : p.1 ∈ J.carrier) (X : ℝ × Space) :
    D.cov p (fun q => a q • Y q) X = diff J a p X • Y p + a p • D.cov p Y X := by
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have h := fderivWithin_fun_smul (side_unique J p hq)
    ((ha p hq).differentiableWithinAt (by simp))
    ((vector_contDiff hY p hq).differentiableWithinAt (by simp))
  rw [cov_space,cov_space,h,diff_space]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,smul_add]
  abel

variable (P : SpherePhase D) (θ : Sphere)

section Rule

variable {r : ℕ} {Y : Fin r → ℝ × Space → Space}

/-- `ΠY = Y - g(Y,N)N` for a spatial field. -/
theorem proj_spatial (y : ℝ × Space → Space) (q : ℝ × Space) :
    P.proj q θ ((0:ℝ),y q) = ((0:ℝ),y q) - D.slice q (y q) (PhaseSlab.normal P q θ) • P.N q θ := by
  have h₁ : D.metric q ((0:ℝ),y q) (D.T q) = 0 := D.space_time q _ _
  have h₂ : D.metric q ((0:ℝ),y q) (P.N q θ) = D.slice q (y q) (PhaseSlab.normal P q θ) :=
    D.space_space q _ _
  change ((0:ℝ),y q) + D.metric q ((0:ℝ),y q) (D.T q) • D.T q -
    D.metric q ((0:ℝ),y q) (P.N q θ) • P.N q θ = _
  rw [h₁,h₂,zero_smul,add_zero]

theorem smooth_N : SmoothVector J fun q => P.N q θ :=
  vector_of_contDiff (((vector_contDiff (P.smooth_L (mem_univ θ))).sub
    (vector_contDiff D.smooth_T)).congr fun q _ => (add_sub_cancel_left (D.T q) (P.N q θ)).symm)

variable {y : ℝ × Space → Space} (hy : SmoothVector J fun q => ((0:ℝ),y q))
include hy

theorem pair_contDiff : ContDiffOn ℝ ∞ (fun q => D.slice q (y q) (PhaseSlab.normal P q θ))
    (side J.carrier Space) :=
  (((metric_contDiff D).clm_apply (vector_contDiff hy)).clm_apply
    (vector_contDiff (smooth_N P θ))).congr fun q _ => (D.space_space q _ _).symm

/-- The projection of a smooth spatial field is a smooth screen field. -/
theorem screen_spatial : P.ScreenVector θ fun q => P.proj q θ ((0:ℝ),y q) where
  smooth := vector_of_contDiff (((vector_contDiff hy).sub ((pair_contDiff P θ hy).smul
    (vector_contDiff (smooth_N P θ)))).congr fun q _ => proj_spatial P θ y q)
  screen _ hq := (P.laws hq (mem_univ θ)).proj_proj _

/-- `Π𝐃_X(ΠY) = Π(𝐃_XY - g(Y,N)𝐃_XN)`. -/
theorem proj_cov_spatial {p : ℝ × Space} (hp : p.1 ∈ J.carrier) (X : ℝ × Space) :
    P.proj p θ (D.cov p (fun q => P.proj q θ ((0:ℝ),y q)) X) =
      P.proj p θ (D.cov p (fun q => ((0:ℝ),y q)) X -
        D.slice p (y p) (PhaseSlab.normal P p θ) • D.cov p (fun q => P.N q θ) X) := by
  have hN := smooth_N P θ
  have ha := pair_contDiff P θ hy
  have hs : SmoothVector J fun q => D.slice q (y q) (PhaseSlab.normal P q θ) • P.N q θ :=
    vector_of_contDiff (ha.smul (vector_contDiff hN))
  rw [show (fun q => P.proj q θ ((0:ℝ),y q)) = fun q => ((0:ℝ),y q) -
    D.slice q (y q) (PhaseSlab.normal P q θ) • P.N q θ from funext (proj_spatial P θ y),
    cov_sub_space hy hs hp,sub_apply,cov_smul_space ha hN hp]
  have h₀ : P.proj p θ (P.N p θ) = 0 := (P.laws hp (mem_univ θ)).proj_N
  rw [map_sub,map_add,map_smul,h₀,smul_zero,zero_add,← map_sub]

end Rule

variable {P θ} {r : ℕ} {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} {Y : Fin r → ℝ × Space → Space}
    {p : ℝ × Space}

/-- `X(T(Y)) = (D_X^PT)(Y) + Σ_i T(…,𝐃_XY_i - g(Y_i,N)𝐃_XN,…)` for spatial fields. -/
theorem spatial_rule (hF : P.ScreenTensor θ F) (hY : ∀ i, SmoothVector J fun q => ((0:ℝ),Y i q))
    (hp : p.1 ∈ J.carrier) (X : ℝ × Space) :
    diff J (fun q => F q fun i => ((0:ℝ),Y i q)) p X = P.DP θ F p X (fun i => ((0:ℝ),Y i p)) +
      ∑ i, F p (update (fun i => ((0:ℝ),Y i p)) i (D.cov p (fun q => ((0:ℝ),Y i q)) X -
        D.slice p (Y i p) (PhaseSlab.normal P p θ) • D.cov p (fun q => P.N q θ) X)) := by
  have hθ := mem_univ θ
  have h := P.DP_eval hF (fun i => screen_spatial P θ (hY i)) hp hθ X
  have h₁ : P.DP θ F p X (fun i => P.proj p θ ((0:ℝ),Y i p)) =
      P.DP θ F p X fun i => ((0:ℝ),Y i p) :=
    MassiveShear.DP_proj hp hθ F X fun i => ((0:ℝ),Y i p)
  have h₂ : diff J (fun q => F q fun i => P.proj q θ ((0:ℝ),Y i q)) p =
      diff J (fun q => F q fun i => ((0:ℝ),Y i q)) p :=
    diff_same (E := Space) (fun q hq =>
      DFunLike.congr_fun (hF.screen q hq) fun i => ((0:ℝ),Y i q)) hp
  have h₃ (i : Fin r) : F p (update (fun i => P.proj p θ ((0:ℝ),Y i p)) i
        (P.DV θ (fun q => P.proj q θ ((0:ℝ),Y i q)) p X)) =
      F p (update (fun i => ((0:ℝ),Y i p)) i (D.cov p (fun q => ((0:ℝ),Y i q)) X -
        D.slice p (Y i p) (PhaseSlab.normal P p θ) • D.cov p (fun q => P.N q θ) X)) := by
    refine Eq.trans ?_ (DFunLike.congr_fun (hF.screen p hp) _)
    refine congrArg (F p) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self,Function.update_self]
      exact proj_cov_spatial P θ (hY j) hp X
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]
      rfl
  rw [h₁,h₂] at h
  simp only [h₃] at h
  rw [h]
  ring

/-- The components in a screen pair are bounded by the length of the spatial part. -/
theorem Adapted.components_le {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b)
    (hp : p.1 ∈ J.carrier) (X : ℝ × Space) :
    ∑ a, D.metric p X (axis b a) ^ 2 ≤ D.length p X.2 ^ 2 := by
  have hs (a : Index) : D.metric p X (axis b a) = observer D p ((0:ℝ),X.2) (axis b a) := by
    have h₀ : D.metric p (D.T p) (axis b a) = 0 := (P.mem_plane.mp (hb.pair.mem a)).1
    have h₁ : (axis b a).1 = 0 := Adapted.fst_of hp h₀
    rw [PhaseSlab.observer_split D hp,PhaseSlab.metric_slice,h₁]
    ring
  have h := hb.one_sq hp (observer D p ((0:ℝ),X.2))
  rw [← PhaseSlab.vsize_flat D hp,PhaseSlab.vsize_slice D hp,Fin.sum_univ_four] at h
  rw [h]
  simp only [hs,Fin.sum_univ_two]
  change observer D p ((0:ℝ),X.2) (b 1) ^ 2 + observer D p ((0:ℝ),X.2) (b 2) ^ 2 ≤ _
  nlinarith [sq_nonneg (observer D p ((0:ℝ),X.2) (b 0)),
    sq_nonneg (observer D p ((0:ℝ),X.2) (b 3))]

/-- Cauchy's inequality for the values of a screen tensor. -/
theorem tensor_le {T : (ℝ × Space) [×r]→L[ℝ] ℝ} (hp : p.1 ∈ J.carrier)
    (hT : AngularGeometry.pull (P.proj p θ) T = T) (m : Fin r → ℝ × Space) :
    |T m| ≤ P.size p θ T * ∏ i, D.length p (m i).2 := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  let e : Index → ℝ × Space := axis b
  let w (i : Fin r) (a : Index) : ℝ := D.metric p (m i) (e a)
  have h₀ : T m = ∑ x : Fin r → Index, (∏ i, w i (x i)) * T (e ∘ x) := by
    have h₁ : T m = T fun i => ∑ a, w i a • e a := by
      refine (DFunLike.congr_fun hT m).symm.trans (congrArg T (funext fun i => ?_))
      exact hb.pair.proj hp (mem_univ θ) (m i)
    rw [h₁,T.map_sum]
    exact sum_congr rfl fun x _ => T.map_smul_univ (fun i => w i (x i)) (e ∘ x)
  have h₂ : ∑ x : Fin r → Index, (∏ i, w i (x i)) ^ 2 ≤ (∏ i, D.length p (m i).2) ^ 2 := by
    have h₃ : ∑ x : Fin r → Index, (∏ i, w i (x i)) ^ 2 = ∏ i, ∑ a, w i a ^ 2 := by
      rw [prod_univ_sum,Fintype.piFinset_univ]
      exact sum_congr rfl fun x _ => (Finset.prod_pow _ _ _).symm
    rw [h₃,← Finset.prod_pow]
    exact prod_le_prod (fun i _ => sum_nonneg fun a _ => sq_nonneg _)
      fun i _ => hb.components_le hp (m i)
  have h₄ : P.size p θ T ^ 2 = ∑ x : Fin r → Index, T (e ∘ x) ^ 2 := by
    rw [hb.pair.size hp (mem_univ θ),frameLength_sq]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (P.size_nonneg _)
    (prod_nonneg fun i _ => Real.sqrt_nonneg _))
  rw [h₀,mul_pow,h₄,mul_comm]
  exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans
    (mul_le_mul_of_nonneg_right h₂ (sum_nonneg fun x _ => sq_nonneg _))

end Curvature.Optical.Buffer
