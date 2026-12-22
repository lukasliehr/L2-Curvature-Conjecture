import Curvature.Initial.ShellIntegration.Compact
import Curvature.Initial.Inversion.Classes
import Curvature.Sobolev.SchwartzDensity

/-!
# Extension from compact tests to the first Sobolev space

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). The
derivative in the estimate is the weak Cartesian gradient
of the L² representative. Only the original high-shell pairing
is passed to the limit.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology ComplexConjugate Distributions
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


open Sobolev (Hs classicalGradient HasWeakGradient)
open FIO.Homogeneous (First)
open Sobolev.Homogeneous (Gradients)

abbrev value : First →L[ℂ] FIO.Scalar := Hs.physical zero_le_one

def gradient : First →ₗ[ℂ] Gradients ℂ :=
  FIO.Homogeneous.gradient.toLinearMap.comp Inversion.Classes.energy

theorem gradient_weak (v : First) : HasWeakGradient ⊤ (value v) (gradient v) := by
  have he := FIO.Homogeneous.includeH1_value v
  exact ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    fun j => ((Inversion.Classes.energy v).weak.2 j).congr (ae_restrict_of_ae he) .rfl⟩

theorem gradient_continuous : Continuous gradient := by
  have hb (v : First) : ‖gradient v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.norm_one_sq (gradient_weak v)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (gradient.mkContinuous 1 hb).continuous

theorem value_test (φ : SchwartzMap Space ℂ) :
    ⇑(value (Hs.ofSchwartz 1 φ)) =ᵐ[volume] φ := by
  rw [value,Hs.physical_ofSchwartz]
  exact φ.coeFn_toLp 2

theorem gradient_test (φ : SchwartzMap Space ℂ) :
    ⇑(gradient (Hs.ofSchwartz 1 φ)) =ᵐ[volume] classicalGradient φ := by
  have hv : HasWeakGradient ⊤ φ (classicalGradient φ) :=
    ⟨φ.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn (φ.smooth 1).contDiffOn _⟩
  have hw : HasWeakGradient ⊤ φ (gradient (Hs.ofSchwartz 1 φ)) :=
    ⟨hv.1,fun i => ((gradient_weak (Hs.ofSchwartz 1 φ)).2 i).congr
      (ae_restrict_of_ae (value_test φ)) .rfl⟩
  simpa using hw.unique hv

theorem norm_ae {E : Type*} [NormedAddCommGroup E] {u : Lp E 2 (volume : Measure Space)}
    {v : Space → E} (he : ⇑u =ᵐ[volume] v) :
    ‖u‖ = lpNorm v 2 volume := by
  rw [Lp.norm_def,eLpNorm_congr_ae he,toReal_eLpNorm ((Lp.memLp u).ae_eq he).1]

theorem pair_congr (F : Space → ℂ) {u v : Space → ℂ} (he : u =ᵐ[volume] v) : pair F u = pair F v :=
  integral_congr_ae (he.mono fun _ hh => by simp only [hh])

theorem pair_continuous {F : Space → ℂ} (hF : MemLp F 2 volume) :
    Continuous (fun v : First => pair F (value v)) := by
  have he (v : First) : pair F (value v) = ⟪value v,hF.toLp _⟫_ℂ := by
    rw [ScalarAssembly.pair_eq hF (Lp.memLp _),Lp.toLp_coeFn]
  simp_rw [he]
  exact value.continuous.inner continuous_const

theorem bracket_continuous (Λ h : ℝ) :
    Continuous (fun v : First => bracket Λ h ‖value v‖ ‖gradient v‖) := by
  have hc := value.continuous.norm
  have hd := gradient_continuous.norm
  exact ((continuous_const.mul hd).add (continuous_const.mul hc)).add
    ((continuous_const.mul hc.sqrt).mul hd.sqrt)

namespace Data
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

include H

theorem fine (hC : 0 ≤ C) (Q : Fine C h) {f : D} (hf : Shell Λ f) (v : First) :
    ‖pair (a.T σ H.bounded f) (value v)‖ ≤
      constant A C * V * ‖f.val‖ * bracket Λ h.val ‖value v‖ ‖gradient v‖ := by
  have hc := isClosed_le (pair_continuous (H.main_mem hf)).norm
    ((continuous_const (y := constant A C * V * ‖f.val‖)).mul (bracket_continuous Λ h.val))
  refine closure_minimal ?_ hc (Hs.dense_compact_physical (F := ℂ) 1 3 v)
  rintro _ ⟨φ,hφ,rfl⟩
  change ‖pair (a.T σ H.bounded f) (value (Hs.ofSchwartz 1 φ))‖ ≤
    _ * bracket Λ h.val ‖value (Hs.ofSchwartz 1 φ)‖ ‖gradient (Hs.ofSchwartz 1 φ)‖
  rw [pair_congr _ (value_test φ),norm_ae (value_test φ),norm_ae (gradient_test φ)]
  exact H.compact hC Q hf (φ.smooth 1) hφ

end Data
end Curvature.Initial.ShellIntegration
