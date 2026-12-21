import Curvature.Initial.Local.Spatial
import Curvature.Initial.RadialCutoff
import Curvature.Optical.PreparedInitial.Spatial
import Curvature.Optical.NormalData.Basic
import Curvature.Weighted.Spaces

/-!
# The two initial metrics and the seed phase

Definition `st:initial-inversion:setting`. Only the background metric
has a flat exterior. The physical metric is arbitrary, smooth and
positive definite. The phase and background agree with their flat
models outside one common radius.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Inversion
open Parabolic.Graph (Field)
open Angular (Sphere)
open RicciCoordinates (Mat)

abbrev X := Angular.Space
abbrev Sign := Angular.Frequency.Sign
abbrev Seed := X × Sphere → ℝ
abbrev Amplitude := X × Sphere → ℂ

local notation "A" => (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2))

structure Metric (g : Field) : Prop where
  smooth : ContDiff ℝ ∞ g
  positive : ∀ x, (g x).PosDef

structure Data (g gbar : Field) (u : Seed) (R₀ : ℝ) : Prop where
  physical : Metric g
  background : Metric gbar
  radius : 1 ≤ R₀
  smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ u
  regular : ∀ x w, Optical.Dx u w x ≠ 0
  flat : ∀ x : X, R₀ ≤ ‖x‖ → gbar x = 1
  exterior : ∀ x : X, R₀ ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫

def G (g : Field) : Field := fun x => (g x)⁻¹

theorem Metric.inverse {g : Field} (h : Metric g) : Metric (G g) :=
  ⟨Parabolic.Graph.inverse_smooth h.smooth h.positive,fun x => (h.positive x).inv⟩

structure Cutoff (χ : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  range : ∀ x, χ x ∈ Icc (0:ℝ) 1
  inside : ∀ x, ‖x‖ ≤ 1 → χ x = 1
  outside : ∀ x, 2 ≤ ‖x‖ → χ x = 0

def χ₀ : X → ℝ := radialCutoff 1 2

theorem cutoff : Cutoff χ₀ := by
  obtain ⟨hs,hk,_,_,hp⟩ := radial_cutoff (V := X) one_pos one_lt_two
  exact ⟨hs,hk,fun x => (hp x).1,fun x => (hp x).2.1,fun x => (hp x).2.2⟩

def scalarNorm (m : ℕ) (f : X → ℂ) := Weighted.unweightedNorm ⊤ m f

def SobolevClass (m : ℕ) (f : X → ℂ) := Weighted.MemSobolev ⊤ m f

theorem scalarNorm_sq (m : ℕ) (f : X → ℂ) :
    scalarNorm m f ^ 2 = ∑ α : Weighted.JetIndex m,
      eLpNorm (Weighted.derivative ⊤ α.val f) 2 volume ^ 2 := by
  rw [scalarNorm,Weighted.unweightedNorm_sq,Weighted.unweightedSq]
  simp [Weighted.vol]

end Curvature.Initial.Inversion
