import Curvature.Initial.CompactPair.Output
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Subtraction before applying the adjoints

Subtract the orthogonal flat Fourier pairing in Cartesian volume.
The difference of the densities is supported in the closed ball,
so the cutoff can be inserted identically on the two sides.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

def bump : ContDiffBump (0:Ambient) :=
  ⟨2*P.G.R₀,4*P.G.R₀,by linarith only [P.G.radius],by linarith only [P.G.radius]⟩

def cut (x : Ambient) : ℂ := bump P x

theorem cut_smooth : ContDiff ℝ 2 (cut P) :=
  Complex.ofRealCLM.contDiff.comp (bump P).contDiff

theorem cut_compact : HasCompactSupport (cut P) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Ambient) (4*P.G.R₀)) fun x hx => mem_closedBall_zero_iff.mpr ?_
  by_contra! h
  have he : bump P x = 0 := (bump P).zero_of_le_dist (by rw [dist_zero_right]; exact h.le)
  exact hx (by simp [cut,he])

theorem cut_one {x : Ambient} (hx : ‖x‖ ≤ P.G.R₀) :
    cut P =ᶠ[𝓝 x] fun _ => 1 := by
  have hh : x ∈ ball (0:Ambient) (bump P).rIn :=
    mem_ball_zero_iff.mpr (show ‖x‖ < 2 * P.G.R₀ by linarith only [hx,P.G.radius])
  filter_upwards [(bump P).eventuallyEq_one_of_mem_ball hh] with y hy
  rw [cut,hy,Pi.one_apply,Complex.ofReal_one]

theorem density_flat {x : Ambient} (hx : P.G.R₀ ≤ ‖x‖) : P.G.metric.J x = 1 := by
  change Real.sqrt (P.G.g x).det = 1
  rw [P.G.flat _ hx,Matrix.det_one,Real.sqrt_one]

theorem density (G : Geometry) (F : Ambient → ℂ) :
    (Integrable F G.volumeG ↔ Integrable (fun x => (G.metric.J x:ℂ) * F x) volume) ∧
    (∫ x, F x ∂G.volumeG) = ∫ x, (G.metric.J x:ℂ) * F x := by
  simpa only [integrableOn_univ,setIntegral_univ,Complex.real_smul] using
    G.metric.weighted_integral isOpen_univ (show (univ : Set Ambient) ⊆ G.metric.Ω from
      Subset.rfl) F

theorem cut_integrable {μ : Measure Ambient} [IsLocallyFiniteMeasure μ]
    {F : Ambient → ℂ} (hF : Continuous F) :
    Integrable (fun x => cut P x * F x) μ :=
  ((cut_smooth P).continuous.mul hF).integrable_of_hasCompactSupport
    ((cut_compact P).mul_right)

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

local notation "U" => output P.pair.left P.G P.b.value f
local notation "V" => output P.pair.right P.G P.c.value g
local notation "U₀" => flatOutput P.pair.left f P.b
local notation "V₀" => flatOutput P.pair.right g P.c

theorem subtract :
    pairing P.G U V =
      (∫ x, cut P x * (U x * star (V x)) ∂P.G.volumeG) -
      ∫ x, cut P x * (U₀ x * star (V₀ x)) := by
  have hd := zero_le_one.trans P.size
  have hc : Continuous (fun x => U x * star (V x)) :=
    (output_continuous _ P.S1_b hd f).mul
      (Complex.conjCLE.continuous.comp (output_continuous _ P.S1_c hd g))
  have hc' : Continuous (fun x => U₀ x * star (V₀ x)) :=
    (flat_continuous _ P.S1_b hd f).mul
      (Complex.conjCLE.continuous.comp (flat_continuous _ P.S1_c hd g))
  have hu := (density P.G _).1.mp (RowHolder.conjugate (mem_left P f) (mem_right P g)).1
  have hv := (RowHolder.conjugate (flat_mem _ P.S1_b hd f) (flat_mem _ P.S1_c hd g)).1
  change Integrable (fun x => (P.G.metric.J x:ℂ) * (U x * star (V x))) volume at hu
  change Integrable (fun x => U₀ x * star (V₀ x)) volume at hv
  have ha := (density P.G _).1.mp (cut_integrable P (μ := P.G.volumeG) hc)
  have hb := cut_integrable P (μ := volume) hc'
  rw [pairing,(density P.G _).2,(density P.G _).2,
    ← sub_zero (∫ x, (P.G.metric.J x:ℂ) * (U x * star (V x))),
    ← flat_zero P f g,← integral_sub hu hv,← integral_sub ha hb]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  by_cases hx : ‖x‖ ≤ P.G.R₀
  · rw [(cut_one P hx).eq_of_nhds,one_mul,one_mul]
  have hx' := (not_le.mp hx).le
  rw [density_flat P hx',exterior _ P.S1_b hd f hx',exterior _ P.S1_c hd g hx']
  simp

end Curvature.Initial.CompactPair
