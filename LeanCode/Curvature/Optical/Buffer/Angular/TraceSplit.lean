import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.Optical.MassiveShear.ShearRow
import Curvature.Optical.PhaseSlab.SliceGradient

/-!
# The screen derivative of the trace

For `st:fd115-1:ordinary`. The induced metric is parallel for the projected connection. Hence
`D_X^Pχ = D_X^Pχ̂ + (Xτ)γ/2` with `|γ| = √2`, and `|D_X^Pχ| ≤ |D_X^Pχ̂| + |Xτ|`.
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
open MassiveShear (chi_screen chiHat_screen screen_tensor DP_pull)
open PhaseSlab (chiHat tau)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ : Sphere)
    {p : ℝ × Space}

/-- The screen projection of a constant vector is a smooth screen field. -/
theorem screen_constant (w : ℝ × Space) : P.ScreenVector θ fun q => P.proj q θ w where
  smooth := by
    have hm := (metric_contDiff D).clm_apply (contDiffOn_const (c := w))
    have hT := vector_contDiff D.smooth_T
    have hN : ContDiffOn ℝ ∞ (fun q => P.N q θ) (side J.carrier Space) :=
      ((vector_contDiff (P.smooth_L (mem_univ θ))).sub hT).congr fun q _ =>
        (add_sub_cancel_left (D.T q) (P.N q θ)).symm
    exact vector_of_contDiff ((contDiffOn_const.add ((hm.clm_apply hT).smul hT)).sub
      ((hm.clm_apply hN).smul hN))
  screen q hq := (P.laws hq (mem_univ θ)).proj_proj w

/-- Smooth tensors of the slab are smooth in the global chart. -/
theorem tensor_contDiff {r : ℕ} {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hF : SmoothTensor J F) : ContDiffOn ℝ ∞ F (side J.carrier Space) := by
  refine ((hF (chartAt Space 0) (chart_mem_maximalAtlas _)).mono
    fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,mem_univ _⟩).congr fun z _ => ?_
  change F z = AngularGeometry.pull (NormalSlab.frame (preferred z) z).inverse (F z)
  rw [PositivePhase.frame_id,ContinuousLinearMap.inverse_id,PositivePhase.pull_id]

theorem tau_contDiff : ContDiffOn ℝ ∞ (fun q => tau P q θ) (side J.carrier Space) :=
  function_contDiff (PhaseSlab.joint_slab (PhaseSlab.joint_tau P) (mem_univ θ))

variable (hp : p.1 ∈ J.carrier)
include hp

/-- `D_X^Pχ = D_X^Pχ̂ + (Xτ)γ/2`. -/
theorem DP_chi (X : ℝ × Space) : P.DP θ (fun q => two (P.jet q θ).chi) p X =
    P.DP θ (fun q => two (chiHat P q θ)) p X +
      (diff J (fun q => tau P q θ) p X / 2) • two (P.jet p θ).gamma := by
  have hθ := mem_univ θ
  have hL := P.laws hp hθ
  refine ContinuousMultilinearMap.ext fun m => ?_
  let Y (i : Fin 2) (q : ℝ × Space) : ℝ × Space := P.proj q θ (m i)
  have hY (i : Fin 2) : P.ScreenVector θ (Y i) := screen_constant P θ (m i)
  have hr (F : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) :
      P.DP θ F p X m = P.DP θ F p X fun i => Y i p :=
    (DFunLike.congr_fun (DP_pull hp hθ F X) m).symm
  have h₁ := P.DP_eval (screen_tensor (chi_screen P) hθ) hY hp hθ X
  have h₂ := P.DP_eval (screen_tensor (chiHat_screen P) hθ) hY hp hθ X
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have hs (q : ℝ × Space) (hq : q.1 ∈ J.carrier) (i : Fin 2) :
      (P.jet q θ).proj (Y i q) = Y i q := (hY i).screen q hq
  have hg {q : ℝ × Space} (hq : q.1 ∈ J.carrier) (Z : ℝ × Space) (i : Fin 2) :
      (P.jet q θ).gamma Z (Y i q) = D.metric q Z (Y i q) := by
    rw [(P.laws hq hθ).gamma_eq,(P.laws hq hθ).proj_symm,hs q hq]
    rfl
  let T (q : ℝ × Space) : ℝ := tau P q θ
  let G (q : ℝ × Space) : ℝ := D.metric q (Y 0 q) (Y 1 q)
  have hT := tau_contDiff P θ
  have hG : ContDiffOn ℝ ∞ G (side J.carrier Space) :=
    ((metric_contDiff D).clm_apply (vector_contDiff (hY 0).smooth)).clm_apply
      (vector_contDiff (hY 1).smooth)
  have hF : ContDiffOn ℝ ∞ (fun q => two (chiHat P q θ) fun i => Y i q) (side J.carrier Space) :=
    FixedFace.Projection.eval_smooth
      (tensor_contDiff (screen_tensor (chiHat_screen P) hθ).smooth)
        fun i => vector_contDiff (hY i).smooth
  have h₃ : ∀ q ∈ side J.carrier Space, two (P.jet q θ).chi (fun i => Y i q) =
      two (chiHat P q θ) (fun i => Y i q) + T q / 2 * G q := fun q hq => by
    change (P.jet q θ).chi (Y 0 q) (Y 1 q) = (P.jet q θ).chi (Y 0 q) (Y 1 q) -
      tau P q θ / 2 * (P.jet q θ).gamma (Y 0 q) (Y 1 q) + _
    rw [hg hq.1]
    ring
  have hd {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (side J.carrier Space)) :
      HasFDerivWithinAt f (fderivWithin ℝ f (side J.carrier Space) p) (side J.carrier Space) p :=
    ((hf p hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₄ : diff J (fun q => two (P.jet q θ).chi fun i => Y i q) p X =
      diff J (fun q => two (chiHat P q θ) fun i => Y i q) p X +
        (T p / 2 * diff J G p X + G p * (diff J T p X / 2)) := by
    have h := (hd hF).add (((hd hT).mul_const (2⁻¹:ℝ)).mul (hd hG))
    have h' := (h.congr (fun q hq => (h₃ q hq).trans (by simp [T,div_eq_mul_inv]))
      ((h₃ p hq).trans (by simp [T,div_eq_mul_inv]))).fderivWithin (side_unique J p hq)
    refine (DFunLike.congr_fun h' X).trans ?_
    simp only [add_apply,smul_apply,smul_eq_mul,diff_space]
    ring
  have h₅ : diff J G p X = D.metric p (D.cov p (Y 0) X) (Y 1 p) +
      D.metric p (Y 0 p) (D.cov p (Y 1) X) :=
    D.metric_rule (hY 0).smooth (hY 1).smooth hp X
  have h₆ (Z : ℝ × Space) (i : Fin 2) :
      (P.jet p θ).gamma (P.proj p θ Z) (Y i p) = D.metric p Z (Y i p) := by
    rw [hg hp]
    exact ((P.laws hp hθ).proj_symm Z (Y i p)).trans (congrArg _ (hs p hp i))
  have h₇ (Z : ℝ × Space) (i : Fin 2) :
      (P.jet p θ).gamma (Y i p) (P.proj p θ Z) = D.metric p (Y i p) Z := by
    change D.metric p ((P.jet p θ).proj _) ((P.jet p θ).proj _) = _
    rw [hs p hp i]
    exact ((P.laws hp hθ).proj_symm (Y i p) _).symm.trans (by
      rw [hs p hp i]
      exact ((P.laws hp hθ).proj_symm (Y i p) Z).symm.trans (by rw [hs p hp i]; rfl))
  have hc (S : Form (ℝ × Space)) (Z : Fin 2 → ℝ × Space) :
      ∑ i, two S (update (fun i => Y i p) i (Z i)) = S (Z 0) (Y 1 p) + S (Y 0 p) (Z 1) := by
    rw [Fin.sum_univ_two]
    rfl
  have hh (Z W : ℝ × Space) : chiHat P p θ Z W = (P.jet p θ).chi Z W -
      T p / 2 * (P.jet p θ).gamma Z W := rfl
  have he : two (P.jet p θ).gamma m = G p := rfl
  rw [hc] at h₁ h₂
  rw [hh,hh] at h₂
  have a₁ := h₆ (D.cov p (Y 0) X) 1
  have a₂ := h₇ (D.cov p (Y 1) X) 0
  change _ = _ - ((P.jet p θ).chi (P.proj p θ (D.cov p (Y 0) X)) _ - T p / 2 *
    (P.jet p θ).gamma (P.proj p θ (D.cov p (Y 0) X)) _ + ((P.jet p θ).chi _
      (P.proj p θ (D.cov p (Y 1) X)) - T p / 2 *
        (P.jet p θ).gamma _ (P.proj p θ (D.cov p (Y 1) X)))) at h₂
  change _ = _ - ((P.jet p θ).chi (P.proj p θ (D.cov p (Y 0) X)) _ +
    (P.jet p θ).chi _ (P.proj p θ (D.cov p (Y 1) X))) at h₁
  rw [a₁,a₂] at h₂
  rw [add_apply,smul_apply,smul_eq_mul,he,hr,hr,h₁,h₂,h₄,h₅]
  change _ = _ + diff J T p X / 2 * G p
  ring

/-- `|D_X^Pχ| ≤ |D_X^Pχ̂| + |Xτ|`. -/
theorem DP_chi_le (X : ℝ × Space) :
    P.size p θ (P.DP θ (fun q => two (P.jet q θ).chi) p X) ≤
      P.size p θ (P.DP θ (fun q => two (chiHat P q θ)) p X) +
        |diff J (fun q => tau P q θ) p X| := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hθ := mem_univ θ
  have hg (i k : Index) : (P.jet p θ).gamma (axis b i) (axis b k) = if i = k then 1 else 0 := by
    change D.metric p ((P.jet p θ).proj _) ((P.jet p θ).proj _) = _
    have h (i : Index) : (P.jet p θ).proj (axis b i) = axis b i := hb.pair.fix hp hθ i
    rw [h,h]
    exact hb.pair.pair i k
  have hs : P.size p θ (two (P.jet p θ).gamma) ≤ 2 := by
    rw [hb.pair.size_two hp hθ]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_two,?_⟩
    simp only [hg,Fin.sum_univ_two]
    norm_num
  rw [DP_chi P θ hp X]
  refine (P.size_add _ _).trans (add_le_add le_rfl ?_)
  rw [P.size_smul,abs_div,abs_two]
  nlinarith [abs_nonneg (diff J (fun q => tau P q θ) p X)]

end Curvature.Optical.Buffer
