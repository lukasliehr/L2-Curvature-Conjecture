import Curvature.Initial.ShellIntegration.Data

/-!
# The Cartesian identity for the three amplitude derivatives

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). Differentiate
the three absolutely convergent integrals. Their leading terms
sum using Xp equal to one, and their lower terms sum to precisely
the Cartesian divergence amplitude.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Differentiate (T integrand leading)
open Sobolev (axis)

private theorem integral_sum {q : Seed} (hq : Measurable q) {B : Fin 3 → Amplitude}
    (hb : ∀ i, Continuous (B i)) {f : D} (hf : f.val ∈ Inversion.Dstar) (x : Space) :
    ∑ i, T q (B i) f.val x = T q (fun z => ∑ i, B i z) f.val x := by
  have hi (i : Fin 3) : Integrable (integrand q (B i) f.val x) volume :=
    Inversion.section_integrable hq (Inversion.admissible_of_continuous (hb i)) ⟨f.val,hf⟩ x
  simp only [T,← Finset.smul_sum]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0:Space)] with ξ hz
  simp only [integrand,if_neg hz,Finset.mul_sum,Finset.sum_mul]

theorem operator_eq {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {b : Amplitude} (hb : Bounded b) (f : D) : a.T σ hb f = T (p u σ) b f.val :=
  Bounds.scalar _ _ _

theorem operator_smooth {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {b : Amplitude} (hb : Bounded b)
    (hs : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)) 𝓘(ℝ,ℂ) ∞ b) (f : D) :
    ContDiff ℝ 1 (a.T σ hb f) := by
  rw [operator_eq]
  exact ((Differentiate.smooth (a.signed σ).smooth hs (ScalarAssembly.radius_pos f)
    (Lp.memLp f.val) (ScalarAssembly.support f))).of_le (by simp)

namespace Data
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

include H

theorem flux_regular (i : Fin 3) (f : D) :
    ContDiff ℝ 1 (a.T σ (H.flux_bound i) f) :=
  operator_smooth a σ _ (flux_smooth a σ H.affine H.smooth i) f

theorem div_continuous (f : D) : Continuous (a.T σ H.div_bound f) := by
  refine a.T_continuous σ _ (fun w => ?_) f
  have hd : Continuous (divergence a σ b) := by
    rw [show divergence a σ b = (fun z => ∑ i, partialX i (flux a σ b i) z)
      from funext fun _ => Finset.sum_apply ..]
    exact continuous_finsetSum _ fun i _ =>
      (Differentiate.partial_smooth (flux_smooth a σ H.affine H.smooth i) i).continuous
  exact hd.comp (continuous_id.prodMk continuous_const)

theorem divergence_identity {f : D} (hf : Shell Λ f) (x : Space) :
    ∑ i, fderiv ℝ (a.T σ (H.flux_bound i) f) x (axis i) =
      Complex.I * a.T σ H.bounded (timesRadius f) x + a.T σ H.div_bound f x := by
  have hd := (a.signed σ).smooth
  have hs := flux_smooth a σ H.affine H.smooth
  have h₁ : Shell Λ (timesRadius f) := by
    filter_upwards [timesRadius_ae f,hf] with ξ he hh ho
    rw [he,Bounds.radial,hh ho,smul_zero]
  have he : ⇑(timesRadius f).val =ᵐ[volume] Differentiate.radial f.val := by
    refine (timesRadius_ae f).trans (.of_forall fun ξ => ?_)
    rw [Bounds.radial,Differentiate.radial,Complex.real_smul]
  have hl (i : Fin 3) :
      fderiv ℝ (a.T σ (H.flux_bound i) f) x (axis i) =
        Complex.I * T (p u σ) (leading (p u σ) (flux a σ b i) i) (timesRadius f).val x +
          T (p u σ) (partialX i (flux a σ b i)) f.val x := by
    rw [operator_eq,Differentiate.derivative hd (hs i) (Lp.memLp _) (ScalarAssembly.support f),
      Differentiate.congr _ _ he]
  have hL (i) := (Differentiate.leading_smooth hd (hs i) i).continuous
  have hD (i) := (Differentiate.partial_smooth (hs i) i).continuous
  simp_rw [hl]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    integral_sum hd.continuous.measurable hL
      (ScalarAssembly.band_annular H.scale le_rfl (h₁.band H.scale)),
    integral_sum hd.continuous.measurable hD
      (ScalarAssembly.band_annular H.scale le_rfl (hf.band H.scale)),operator_eq,operator_eq]
  rw [show divergence a σ b = (fun z => ∑ i, partialX i (flux a σ b i) z)
    from funext fun _ => Finset.sum_apply ..,funext (leading_sum a σ b)]

end Data
end Curvature.Initial.ShellIntegration
