import Curvature.Initial.StripSelection
import Curvature.Initial.SelectedAngular

/-!
# Choice of physical seed and input threshold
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
open SelectedAngular (Estimates)

variable {a : Extension.Classical.Choices} {A : Extension.Classical.Setup a} {p₀ : Parameters A}

def threshold (C δ : ℝ) := min δ (8*C)⁻¹

theorem small {C δ ε : ℝ} (hc : 1 ≤ C) (hε : 0 ≤ ε) (hs : ε ≤ threshold C δ) :
    ε ≤ δ ∧ C*ε ∈ Icc (0:ℝ) (1/8) := by
  obtain ⟨hl,hr⟩ := le_min_iff.mp hs
  have hp := zero_lt_one.trans_le hc
  rw [← one_div,le_div_iff₀ (by positivity)] at hr
  exact ⟨hl,mul_nonneg hp.le hε,by linarith only [hr]⟩

theorem threshold_mem {C δ : ℝ} (hc : 1 ≤ C) (hd : 0 < δ) :
    threshold C δ ∈ Ioc (0:ℝ) δ :=
  ⟨lt_min hd (by positivity),min_le_left ..⟩

/-- All selections, constants and thresholds are independent of
the cutoff datum and the choice of horizontal bases. -/
structure Choice (a : CutoffData.Choices p₀) (φ : CutoffData.Spatial) where
  strip : Preparation p₀
  profile : strip.dyadic = a.dyadic
  M : ℝ
  δ : ℝ
  bound : 1 ≤ M
  range : δ ∈ Ioc (0:ℝ) strip.threshold
  estimates : ∀ D : CutoffInput p₀, 0 < D.d.η.toReal → D.d.η.toReal ≤ δ →
    ∀ (S : NormalPacket.Member strip D) (B : Frame), Estimates strip D S B M

theorem exists_choice (a : CutoffData.Choices p₀) (φ : CutoffData.Spatial) :
    Nonempty (Choice a φ) := by
  obtain ⟨P,hP,_⟩ := SelectedStrip.of_cutoff a
  obtain ⟨M,hM,δ,hδ,he⟩ := SelectedAngular.uniform P
  exact ⟨P,hP,M,δ,hM,hδ,he⟩

namespace Choice
variable {a₀ : CutoffData.Choices p₀} {φ : CutoffData.Spatial} (W : Choice a₀ φ)

def C := SelectedAngular.constant W.M φ
def εS := threshold W.C W.δ

theorem one : 1 ≤ W.C :=
  W.bound.trans (SelectedAngular.constant_ge (zero_le_one.trans W.bound) φ)

theorem positive : 0 < W.εS := (threshold_mem W.one W.range.1).1

theorem below : W.εS ≤ W.strip.threshold :=
  (threshold_mem W.one W.range.1).2.trans W.range.2

theorem unit : W.εS ≤ 1 := (W.strip.bounds W.below).2.1

variable (D : CutoffInput p₀) (hs : D.d.η.toReal ≤ W.εS) (B : Frame)

def family := W.strip.uniform D (hs.trans W.below)
def graph := phase (W.family D hs) B
def seed := U φ (W.graph D hs B)

theorem angular (hp : 0 < D.d.η.toReal) :
    Estimates W.strip D (W.family D hs) B W.M :=
  W.estimates D hp (small W.one hp.le hs).1 _ _

theorem selection (hp : 0 < D.d.η.toReal) :
    StripSelection.Result W.strip ⟨D,hp⟩ (hs.trans W.below) B :=
  StripSelection.selected _ _ _ _

theorem exterior (x : Space) (hx : 3/2 ≤ ‖x‖) (w : Sphere) :
    W.seed D hs B (x,w) = ⟪x,w.val⟫ := CutoffData.U_exterior φ _ hx

end Choice

end Curvature.Initial.PhysicalSeed
