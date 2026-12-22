import Curvature.Initial.PhysicalSeed.Result
import Curvature.Initial.PhysicalSeed.Zero
import Curvature.Initial.AuxiliaryMetric

/-!
# Physical seed from the optical charts, `st:fd089-2:seed`
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

open Annulus (CutoffInput Parameters)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U)
open Inversion (flat)
variable {a : Extension.Classical.Choices} {A : Extension.Classical.Setup a} {p₀ : Parameters A}
    {a₀ : CutoffData.Choices p₀} {φ : CutoffData.Spatial}

namespace Choice
variable (W : Choice a₀ φ) (D : CutoffInput p₀) (hs : D.d.η.toReal ≤ W.εS)
    (B : Frame)

local notation "V" => W.seed D hs B
local notation "ε" => D.d.η.toReal

theorem positive_input (hp : 0 < ε) : Result D.h D.g V (W.C * ε) := by
  have ha := W.angular D hs B hp
  have hm := AuxiliaryMetric.result (W.strip.normalized D) W.strip.one hp (hs.trans W.unit)
  exact result hm.physical hm.auxiliary hm.elliptic.1 (fun _ hx => (hm.core _ hx).1)
    (fun _ hx => (hm.outer _ hx).1) (ha.smooth φ) (W.exterior D hs B)
    (small W.one hp.le hs).2 (ha.full φ)

theorem all_sizes : Result D.h D.g V (W.C * ε) := by
  rcases (show 0 ≤ ε from ENNReal.toReal_nonneg).eq_or_lt with hz | hp
  · have hh := W.strip.normalized D
    have hg : Inversion.Metric D.h := ⟨hh.smooth.1,AuxiliaryMetric.physical_positive D⟩
    have hk : Inversion.Metric D.g := ⟨hh.smooth.2.2.1,D.positive⟩
    rw [W.flat_value D hs B hz.symm,← hz,mul_zero]
    exact result hg hk hh.elliptic.1 (fun _ hx => (hh.core _ hx).1)
      (fun _ hx => (hh.outer _ hx).1) Inversion.flat_smooth_phase (fun _ _ _ => rfl)
      ⟨le_rfl,by norm_num⟩ (flat_zero.trans_le zero_le)
  exact W.positive_input D hs B hp

end Choice

theorem seed (a₀ : CutoffData.Choices p₀) (φ : CutoffData.Spatial)
    (_spectral : Heat.Bands.Cutoff) (β : ℝ) (_hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    ∃ W : Choice a₀ φ, 1 ≤ W.C ∧ W.εS ∈ Ioc (0:ℝ) 1 ∧
      ∀ (D : CutoffInput p₀) (hp : 0 < D.d.η.toReal) (hs : D.d.η.toReal ≤ W.εS)
        (B : Frame), StripSelection.Result W.strip ⟨D,hp⟩ (hs.trans W.below) B ∧
          Result D.h D.g (W.seed D hs B) (W.C * D.d.η.toReal) := by
  obtain ⟨W⟩ := exists_choice a₀ φ
  exact ⟨W,W.one,⟨W.positive,W.unit⟩,fun D hp hs B =>
    ⟨W.selection D hs B hp,W.positive_input D hs B hp⟩⟩

end Curvature.Initial.PhysicalSeed
