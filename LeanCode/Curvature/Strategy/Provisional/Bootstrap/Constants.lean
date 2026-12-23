import Curvature.Strategy.Provisional.Bootstrap.Faces
import Curvature.Strategy.Provisional.Frame

/-!
# Constants and outputs of the broad-row bootstrap

For `st:fd152-4:bootstrap`. The constants are numbers with their order `1 ≤ K_f ≤ K_sh ≤ C_s ≤ C_br`
and the two thresholds. They are chosen before the datum, the prefix and its qualitative bounds. The
outputs on one prefix are the parallel frame at `K_f` with the improved deviations, the hypotheses
of the sharp prefix at `(K_sh,h,η)`, all sharp estimates at `C_s` and their consequences.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical
open Optical.Bootstrap.SharpEstimate (Full)
open Optical.FixedFace.Traces (Primitive)
open Optical.NormalData (Event Sign)

/-- The constants of `st:fd152-4:bootstrap` for the distortion bound `d₀`: the comparison D of the
labels, the cap constant C, the constants `C_o` and `C_ℓ` of the ordinary and lapse bounds, `K_f` of
the parallel frame, `C_s`, `C_br` and the thresholds `h₀` and `a₀`. -/
structure BootstrapConstants (d₀ : ℝ) where
  chart : ℝ
  initial : ℝ
  ordinary : ℝ
  lapse : ℝ
  frame : ℝ
  sharp : ℝ
  broad : ℝ
  size : ℝ
  threshold : ℝ
  one_frame : 1 ≤ frame
  frame_le : frame ≤ sharpCost (prefixConstant d₀) chart frame initial ordinary lapse
  cost_le : sharpCost (prefixConstant d₀) chart frame initial ordinary lapse ≤ sharp
  sharp_le : sharp ≤ broad
  size_mem : size ∈ Ioc (0:ℝ) (1/1000)
  threshold_mem : threshold ∈ Ioc (0:ℝ) 1

namespace BootstrapConstants

variable {d₀ : ℝ} (k : BootstrapConstants d₀)

/-- The constant `K_sh` of the sharp prefix. -/
def cost : ℝ := sharpCost (prefixConstant d₀) k.chart k.frame k.initial k.ordinary k.lapse

/-- The order `1 ≤ K_f ≤ K_sh ≤ C_s ≤ C_br`. -/
theorem order : 1 ≤ k.frame ∧ k.frame ≤ k.cost ∧ k.cost ≤ k.sharp ∧ k.sharp ≤ k.broad :=
  ⟨k.one_frame,k.frame_le,k.cost_le,k.sharp_le⟩

theorem one_sharp : 1 ≤ k.sharp := k.one_frame.trans (k.frame_le.trans k.cost_le)

theorem one_broad : 1 ≤ k.broad := k.one_sharp.trans k.sharp_le

/-- The hypothesis `η ≤ 1` of the inputs follows from the threshold. -/
theorem size_le_one {η : ℝ} (h : η ≤ k.threshold) : η ≤ 1 := h.trans k.threshold_mem.2

end BootstrapConstants

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d d₀ : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The conclusions of `st:fd152-4:bootstrap` on one prefix with a normal record at `d₀` and a
qualitative record R. The labels of R have the unique positive parallel frame with the planar
setting at `K_f`. Its deviations are at most `K_f(C_brη+η)` and its mixed derivatives and rotation
form at most `K_fη`. The labels satisfy the hypotheses of the prefix of `st:fd112-2:prefix` at
`(K_sh,h,η)`. On every face all bounds and decompositions of `st:a16-sharp:main` hold with `C_s`,
in particular the sharp bounds in every planar setting at `K_f` and the scalar primitive of `nρ`
whose four norms have the sum at most `C_sη`. -/
structure PrefixBootstrap (k : BootstrapConstants d₀) (h : ℝ) (I : Inputs P D hs S d z)
    (N : NormalRecord I d₀) (R : I.Qualitative N.comparison) : Prop where
  frame_inputs : R.toPrefixLabels.FrameInputs P.seed.heat k.chart k.initial k.ordinary k.lapse
    D.d.η.toReal z.η (k.broad * z.η)
  frames : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), (R.graphChart σ θ).ParallelFrame I.orientation v
    (frame_inputs.broad σ θ v) k.frame
  sharp_inputs : R.toPrefixLabels.SharpInputs P.seed.heat k.chart k.initial k.ordinary k.lapse
    D.d.η.toReal z.m z.η h
  small : h + z.η ≤ Optical.Bootstrap.threshold
    (sharpCost (prefixConstant d₀) k.chart k.frame k.initial k.ordinary k.lapse)
  full : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), Full
    (sharp_inputs.face k.one_frame P.seed.fourier z.η_mem.1 small σ θ v) k.sharp
  sharp : ∀ Q : R.toPrefixLabels.PlanarSettings k.frame, I.Sharp (hc := N.comparison) Q k.sharp
  sources : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), ∃ Q : Primitive S (R.toPrefixLabels.source σ θ v),
    Q.size ≤ ENNReal.ofReal (k.sharp * z.η)

namespace PrefixBootstrap

variable {k : BootstrapConstants d₀} {h : ℝ} {I : Inputs P D hs S d z} {N : NormalRecord I d₀}
    {R : I.Qualitative N.comparison} (B : PrefixBootstrap k h I N R)
include B

/-- The prefix of `st:fd112-2:prefix` at `(K_sh,h,η)` in the graph labels, with the Fourier and heat
profiles of the preparation. -/
def sharpPrefix : Bootstrap.Prefix P.seed.fourier P.seed.heat k.cost h z.η S :=
  B.sharp_inputs.sharpPrefix k.one_frame P.seed.fourier

variable (σ : Sign) (θ : Sphere) (v : ℝ)

/-- The bounds of `st:alignment:broad-frame:bounds`: `K_f(1+C_br)η` for the three deviations and
`K_fη` for the mixed derivatives and for the rotation form. -/
theorem frame_bounds :
    (B.frame_inputs.broad σ θ v).uniformSize ≤
        ENNReal.ofReal (k.frame * (1 + k.broad) * z.η) ∧
      (B.frame_inputs.broad σ θ v).derivativeSize ≤ ENNReal.ofReal (k.frame * z.η) ∧
        (B.frame_inputs.broad σ θ v).rotationSize ≤ ENNReal.ofReal (k.frame * z.η) := by
  have hf := (B.frames σ θ v).bounds
  refine ⟨hf.uniform.trans_eq (congrArg ENNReal.ofReal ?_),hf.derivatives,hf.rotation⟩
  ring

/-- A planar setting at `K_f` on every face of the graph labels. -/
theorem exists_setting : Nonempty (R.toPrefixLabels.PlanarSettings k.frame) :=
  ⟨fun σ θ v => (B.frames σ θ v).setting.choose⟩

end PrefixBootstrap
end Curvature.Strategy.Provisional
