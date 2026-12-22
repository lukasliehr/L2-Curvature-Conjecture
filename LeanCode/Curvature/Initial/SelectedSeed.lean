import Curvature.Initial.PhysicalSeed
import Curvature.Initial.SelectedParameters

/-!
# The cutoff input and both signed orderings, `st:fd091-1:seed`
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedSeed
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

open PhysicalSeed (Choice PhaseFields)
open Optical.PreparedInitial (M₀)
open StripSelection (Frame)
open Annulus (CutoffInput Parameters)

theorem exchange (u : Seed) (σ τ : Sign) :
    ∃ γ : Sign, p (p u σ) τ = p u γ := by
  rcases signs σ with rfl|rfl
  · exact ⟨τ,by rw [show p u plus = u from Optical.NormalData.signed_plus _]⟩
  rcases signs τ with rfl|rfl
  · exact ⟨minus,Optical.NormalData.signed_plus _⟩
  refine ⟨plus,?_⟩
  funext z
  simp [p]

structure Charts (g : Field) (u : Seed) (K : ℝ) : Prop where
  phase : PhaseFields u K
  affine : ∀ x : Space, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫
  physical : SignedChart.MetricBounds g u 2

theorem charts {b : ℝ} (H : PhysicalSeed.Result g h u b) (σ τ : Sign) :
    Charts g (p (p u σ) τ) (M₀ u) := by
  obtain ⟨γ,hγ⟩ := exchange u σ τ
  rw [hγ]
  exact ⟨H.signed γ,fun _ hx => Inversion.p_exterior H.data γ hx,H.estimates γ⟩

theorem flat_chart (σ τ : Sign) (w : Sphere) (x : Space) :
    phaseMap (p (p Inversion.flat σ) τ) w x = (SignedChart.iso w).symm x := by
  obtain ⟨γ,hγ⟩ := exchange Inversion.flat σ τ
  rw [hγ]
  exact (SignedChart.iso w).eq_symm_apply.mpr (PhysicalSeed.flat_map γ w x)

variable {a : Extension.Classical.Choices} {A : Extension.Classical.Setup a} {p₀ : Parameters A}
    (P : SelectedParameters p₀)

abbrev Selection (P : SelectedParameters p₀) := Choice P.choices P.spatial

def threshold (W : Selection P) := min W.εS p₀.η₁

theorem range (W : Selection P) : threshold P W ∈ Ioc (0:ℝ) p₀.η₁ :=
  ⟨lt_min W.positive p₀.eta_range.1,min_le_right ..⟩

variable (W : Selection P) (D : CutoffInput p₀) (hs : D.d.η.toReal ≤ threshold P W) (B : Frame)

def phase := W.seed D (hs.trans (min_le_left ..)) B
local notation "V" => phase P W D hs B
local notation "ε" => D.d.η.toReal

structure Result : Prop where
  normalized : Annulus.Defects.Conclusion D W.strip.Cdata W.strip.T
  positive : ∀ hp : 0 < D.d.η.toReal, StripSelection.Result W.strip ⟨D,hp⟩
    ((hs.trans (min_le_left ..)).trans W.below) B
  zero : D.d.η.toReal = 0 →
    D.h = (fun _ => 1) ∧ D.g = (fun _ => 1) ∧ D.k = (fun _ => 0) ∧
      V = Inversion.flat ∧ M₀ V = 0
  seed : PhysicalSeed.Result D.h D.g V (W.C * D.d.η.toReal)
  orderings : ∀ σ τ : Sign, Charts D.h (p (p V σ) τ) (M₀ V)

theorem result : Result P W D hs B := by
  have ht := hs.trans (min_le_left ..)
  have he := W.all_sizes D ht B
  exact ⟨W.strip.normalized D,W.selection D ht B,W.flat_seed D ht B,he,charts he⟩

theorem uniform :
    ∃ W : Selection P, threshold P W ∈ Ioc (0:ℝ) p₀.η₁ ∧
      ∀ (D : CutoffInput p₀) (hs : D.d.η.toReal ≤ threshold P W) (B : Frame), Result P W D hs B := by
  obtain ⟨W⟩ := PhysicalSeed.exists_choice P.choices P.spatial
  exact ⟨W,range P W,result P W⟩

end Curvature.Initial.SelectedSeed
