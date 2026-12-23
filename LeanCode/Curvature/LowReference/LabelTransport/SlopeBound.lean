import Curvature.LowReference.Export.Result

/-!
# The null lapses of the exported phases

For Lemma `st:fd180-6:transport`. Let C be a chart comparison of the phases of a framed product. The
first component of the derivative of `Ψ = (u,d_ω u)` is `du`. The upper comparison for the slice
gradient of u and the lower one for the vector v with `dΨ v = (1,0)` give `C⁻¹ ≤ |∇u|² ≤ C` on the
whole slab. The slopes of the exported phases are the slopes on the product, so their null lapses
have one common bound on the slab, for both signs and all angles.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.LabelTransport

universe u

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Bel (ChartPoint)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign Ψ minus plus)
open Registration.UnitTime (sign)
open Selected (BufferNumbers SelectedProduct)
open Strategy.Provisional (PhasePair)
open Terminal (ChartComparison InputChoices PreparedInput)

section Product

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} {B : Framed S} {Q : PhasePair B} {C : ℝ}

/-- The slice gradient represents the spatial derivative of the phase. -/
theorem grad_pairing (Q : PhasePair B) (τ : Sign) (θ : Sphere) {z : ChartPoint} (hz : z ∈ slab S)
    (v : X) : B.g z (Q.grad τ θ z) v = fderiv ℝ (fun x => Q.u τ (z.1,x,θ)) z.2 v := by
  have hd := Strategy.Provisional.space_pair B hz (Q.phase_diff τ θ hz) v
  have hf := Optical.AngularGeometry.NormalSlab.slice_deriv (J := B.times) hz.1
    (Q.phase_diff τ θ hz)
  exact hd.trans (DFunLike.congr_fun hf.fderiv v).symm

/-- The first component of the derivative of `Ψ` is the derivative of the phase. -/
theorem fst_derivative (H : ChartComparison Q C) (τ : Sign) (θ : Sphere) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x v : Angular.Space) : (fderiv ℝ (Ψ (Q.u τ) t θ) x v).fst =
      fderiv ℝ (fun x => Q.u τ (t,x,θ)) x v := by
  obtain ⟨e,he⟩ := H.diffeomorphic τ t ht θ
  have hd : DifferentiableAt ℝ (Ψ (Q.u τ) t θ) x := by
    rw [← he]
    exact e.contMDiff.contDiff.differentiable (by simp) x
  let L : Optical.PhaseSpace θ →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ _
  have h : HasFDerivAt (fun x => L (Ψ (Q.u τ) t θ x))
      (L.comp (fderiv ℝ (Ψ (Q.u τ) t θ) x)) x := L.hasFDerivAt.comp x hd.hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv v).symm

/-- The derivative of `Ψ` is onto. -/
theorem derivative_surjective (H : ChartComparison Q C) (τ : Sign) (θ : Sphere) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Angular.Space) (y : Optical.PhaseSpace θ) :
    ∃ v, fderiv ℝ (Ψ (Q.u τ) t θ) x v = y := by
  obtain ⟨e,he⟩ := H.diffeomorphic τ t ht θ
  obtain ⟨v,hv⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective y
  refine ⟨v,Eq.trans ?_ hv⟩
  rw [← he]
  have h : mfderiv 𝓘(ℝ,Angular.Space) 𝓘(ℝ,Optical.PhaseSpace θ) e x = fderiv ℝ e x :=
    mfderiv_eq_fderiv
  exact (DFunLike.congr_fun h v).symm

/-- The square of the slope is at most C. -/
theorem slope_upper (H : ChartComparison Q C) (τ : Sign) (θ : Sphere) {z : ChartPoint}
    (hz : z ∈ slab S) : Q.slope τ θ z ^ 2 ≤ C := by
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  have hs : B.g z (Q.grad τ θ z) (Q.grad τ θ z) = Q.slope τ θ z ^ 2 :=
    (Real.sq_sqrt (B.nonneg hz _)).symm
  have hp := pow_pos (Q.slope_pos τ θ hz) 2
  have h₁ : C⁻¹ * ‖fderiv ℝ (Ψ (Q.u τ) z.1 θ) z.2 (Q.grad τ θ z)‖ ^ 2 ≤ Q.slope τ θ z ^ 2 :=
    (H.compared τ z.1 hz.1 θ z.2 (Q.grad τ θ z)).1.trans_eq hs
  have h₂ := (fst_derivative H τ θ hz.1 z.2 (Q.grad τ θ z)).trans
    ((grad_pairing Q τ θ hz _).symm.trans hs)
  have h₃ := WithLp.prod_norm_sq_eq_of_L2 (fderiv ℝ (Ψ (Q.u τ) z.1 θ) z.2 (Q.grad τ θ z))
  rw [h₂,Real.norm_eq_abs,sq_abs] at h₃
  rw [inv_mul_le_iff₀ hC,h₃] at h₁
  have h₄ : Q.slope τ θ z ^ 2 * Q.slope τ θ z ^ 2 ≤ C * Q.slope τ θ z ^ 2 := by
    linarith [sq_nonneg ‖(fderiv ℝ (Ψ (Q.u τ) z.1 θ) z.2 (Q.grad τ θ z)).snd‖,
      sq (Q.slope τ θ z ^ 2)]
  exact le_of_mul_le_mul_right h₄ hp

/-- The square of the slope is at least `C⁻¹`. -/
theorem slope_lower (H : ChartComparison Q C) (τ : Sign) (θ : Sphere) {z : ChartPoint}
    (hz : z ∈ slab S) : C⁻¹ ≤ Q.slope τ θ z ^ 2 := by
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  have hs : B.g z (Q.grad τ θ z) (Q.grad τ θ z) = Q.slope τ θ z ^ 2 :=
    (Real.sq_sqrt (B.nonneg hz _)).symm
  obtain ⟨v,hv⟩ := derivative_surjective H τ θ hz.1 z.2 (WithLp.toLp 2 ((1:ℝ),0))
  have h₂ : ‖(WithLp.toLp 2 ((1:ℝ),0) : Optical.PhaseSpace θ)‖ ^ 2 = 1 :=
    (WithLp.prod_norm_sq_eq_of_L2 _).trans (by simp)
  have h₁ : B.g z v v ≤ C := by
    refine (H.compared τ z.1 hz.1 θ z.2 v).2.trans_eq ?_
    rw [hv,h₂,mul_one]
  have h₃ : B.g z (Q.grad τ θ z) v = 1 :=
    (grad_pairing Q τ θ hz v).trans ((fst_derivative H τ θ hz.1 z.2 v).symm.trans
      (congrArg WithLp.fst hv))
  have h₄ : B.g z (C • Q.grad τ θ z - v) (C • Q.grad τ θ z - v) =
      C * (C * B.g z (Q.grad τ θ z) (Q.grad τ θ z) - B.g z (Q.grad τ θ z) v) -
        (C * B.g z v (Q.grad τ θ z) - B.g z v v) := by
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    ring
  have h₅ := B.nonneg hz (C • Q.grad τ θ z - v)
  rw [h₄,hs,h₃,B.symmetric z hz v,h₃] at h₅
  rw [inv_le_iff_one_le_mul₀ hC]
  have h₆ : C * 1 ≤ C * (C * Q.slope τ θ z ^ 2) := by linarith
  exact (le_of_mul_le_mul_left h₆ hC).trans_eq (mul_comm _ _)

end Product

section Export

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1)
    (b : Bool)

/-- One number bounds the null lapses of both exported phases on the whole slab from above and from
below. -/
theorem exists_lapse_bound : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ i θ p, (R.exportedPhases b i).b θ p ∈ Icc C₀⁻¹ C₀ := by
  obtain ⟨C,H⟩ := R.comparison
  have h₁ : 1 ≤ √C := Real.one_le_sqrt.mpr H.one_le
  have h₀ : 0 < √C := zero_lt_one.trans_le h₁
  have hC : √C ^ 2 = C := Real.sq_sqrt (zero_le_one.trans H.one_le)
  have key (τ : Strategy.Sign) (θ : Sphere) (q : R.M) :
      (R.exportedPhase b τ).b θ q ∈ Icc (√C)⁻¹ √C := by
    have hz := Selected.pointLabels_mem (d := R.development) q
    have hs : Coarea.slope (𝓡∂ 4) R.g (R.signedClock b) (R.exportPhase b τ θ) q =
        R.phases.slope τ θ (Selected.pointLabels R.development q) :=
      (R.exportPhase_slope b τ θ q).trans (Selected.slab_derivatives R.framed R.phases τ θ q).2
    have hb : (R.exportedPhase b τ).b θ q =
        (R.phases.slope τ θ (Selected.pointLabels R.development q))⁻¹ := congrArg Inv.inv hs
    have hp := R.phases.slope_pos τ θ hz
    have h₂ := slope_upper H τ θ hz
    have h₃ := slope_lower H τ θ hz
    rw [hb]
    refine ⟨inv_anti₀ hp ?_,inv_le_of_inv_le₀ h₀ ?_⟩
    · exact le_of_sq_le_sq (h₂.trans_eq hC.symm) h₀.le
    · refine le_of_sq_le_sq ?_ hp.le
      rw [inv_pow,hC]
      exact h₃
  refine ⟨√C,h₁,fun i θ q => ?_⟩
  fin_cases i
  · exact key plus θ q
  · exact key minus θ q

end Export

end Curvature.LowReference.LabelTransport
