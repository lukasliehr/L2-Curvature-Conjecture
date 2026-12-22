import Curvature.Initial.ShellIntegration.Tests
import Curvature.Fourier.Normalization.Gradient

/-!
# One high-shell integration and angular freezing

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). The
constant depends only on A and the fine partition constant C.
Select any width in (0,1] independently of the shell scale.
The test can be given as a Sobolev element or an arbitrary
representative with its square-integrable weak gradient.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology ComplexConjugate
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


open FIO.Homogeneous (First)
open Sobolev (HasWeakGradient Hs)
open Sobolev.Homogeneous (Gradients)

theorem block_shell (f : D) (j : ℕ) :
    Shell (2^j) (ScalarAssembly.block (j+1) f) := by
  filter_upwards [ScalarAssembly.block_ae (j+1) f] with ξ he ho
  refine he.trans (indicator_of_notMem ?_ _)
  intro hξ
  have hh : ‖ξ‖ ∈ Ico ((2:ℝ)^j) (2^(j+1)) := hξ
  exact ho ⟨hh.1,by rw [pow_succ'] at hh; exact hh.2.le⟩

namespace Data
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

include H

theorem estimate (P : Partitions) {f : D} (hf : Shell Λ f) (v : First) (h : ℝ)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    ‖pair (a.T σ H.bounded f) (value v)‖ ≤ constant A P.C * V * ‖f.val‖ *
      (Λ⁻¹ * ‖gradient v‖ + (Λ*h^2)^(-(1/4:ℝ)) * ‖value v‖ +
        h * √‖value v‖ * √‖gradient v‖) :=
  H.fine (zero_le_one.trans P.constant) (P.fine ⟨h,hh⟩) hf v

theorem weak_estimate (P : Partitions) {f : D} (hf : Shell Λ f)
    {v : Space → ℂ} {G : Gradients ℂ} (hv : MemLp v 2 volume) (hd : HasWeakGradient ⊤ v G)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) :
    ‖pair (a.T σ H.bounded f) v‖ ≤ constant A P.C * V * ‖f.val‖ *
      (Λ⁻¹ * ‖G‖ + (Λ*h^2)^(-(1/4:ℝ)) * lpNorm v 2 volume +
        h * √(lpNorm v 2 volume) * √‖G‖) := by
  have hg : HasWeakGradient ⊤ (hv.toLp v) G :=
    ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      fun i => (hd.2 i).congr (ae_restrict_of_ae hv.coeFn_toLp.symm) .rfl⟩
  obtain ⟨g,hg',_⟩ := Sobolev.weak_gradient_components hg
  have hu : hv.toLp v ∈ Set.range value :=
    (Fourier.Normalization.radial_iff_one _).mp
      ((Fourier.Normalization.radial_iff_partials _).mpr (fun i => ⟨g i,hg' i⟩))
  obtain ⟨w,hw⟩ := hu
  have he : ⇑(value w) =ᵐ[volume] v := by rw [hw]; exact hv.coeFn_toLp
  have he' : gradient w = G := by
    rw [← hw] at hg
    apply Lp.ext
    simpa using (gradient_weak w).unique hg
  have ht := H.estimate P hf w h hh
  rwa [pair_congr _ he,norm_ae he,he'] at ht

end Data
end Curvature.Initial.ShellIntegration
