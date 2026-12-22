import Curvature.Initial.DiagonalCaps.Bounds
import Curvature.Initial.DiagonalCaps.Exterior
import Curvature.Initial.DiagonalCaps.Operator

/-!
# Cap pairs in the double-divergence setting

Definition 62.7 (`st:initial-dd:caps`). The spectral inputs on
the left and right are separate subspaces of L²(dξ). Their cap
bounds are tested with the same constants and the unnormalized
operator on both sides.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form)
open FIO (Scalar)
open Differentiate (unit)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


/-- The fixed constants and estimates of Definition 62.7 for a
specific cap pair, including the center count from (P1). -/
structure Pair.Inputs {A : Caps} (D : Pair A) (G : Geometry)
    (ε C₁ Ctr Clat c₀ c₁ c₂ C₂ Cco : ℝ) : Prop where
  small : ε ∈ Ioc (0 : ℝ) 1
  constant : 1 ≤ C₁
  geometry₂ : G.G2 ε C₁
  geometry₃ : G.G3 ε C₁
  geometry₄ : G.G4 ε C₁
  geometry₅ : G.G5 ε C₁
  trace : G.G6 Ctr
  lattice : Lattice A Clat
  angles : D.P3 G c₀ c₁ c₂
  cap_pos : 0 < C₂
  coarea_pos : 0 < Cco
  cap_left : D.left.C1 G 1 C₂
  cap_right : D.right.C1 G 1 C₂
  coarea_left : D.left.C2 G 1 Cco
  coarea_right : D.right.C2 G 1 Cco

theorem pairing_integrable {G : Geometry} {F H : Ambient → ℂ}
    (hF : MemLp F 2 G.volumeG) (hH : MemLp H 2 G.volumeG) :
    Integrable (fun x => F x * star (H x)) G.volumeG :=
  hF.integrable_mul hH.star

namespace Side

variable {A : Caps} (D : Side A)

/-- A bounded Borel amplitude given only on the closed cap can
be used in the full-sphere formula without changing its values there. -/
theorem exists_extension (b : Ambient × D.cap → ℂ) (hb : Measurable b)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖b z‖ ≤ C) :
    ∃ B : Inversion.Amplitude, Bounds.Bounded B ∧
      (∀ x (w : D.cap), B (x,w.val) = b (x,w)) ∧ ∀ x w, w ∉ D.cap → B (x,w) = 0 := by
  classical
  let U : Set (Ambient × Sphere) := Prod.snd ⁻¹' D.cap
  let f (z : U) := b (z.val.1,⟨z.val.2,z.property⟩)
  have hf : Measurable f := hb.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
    (measurable_snd.comp measurable_subtype_coe).subtype_mk)
  let B : Inversion.Amplitude := fun z => if hz : z ∈ U then f ⟨z,hz⟩ else 0
  have hm : Measurable B := hf.dite (g := fun _ => 0) measurable_const
    ((A.cap_borel D.center).preimage measurable_snd)
  refine ⟨B,⟨hm,C,hC,?_⟩,?_,?_⟩
  · intro z
    unfold B
    split
    · exact h _
    · rwa [norm_zero]
  · intro x w
    unfold B
    rw [dif_pos (show (x,w.val) ∈ U from w.property)]
  · intro x w hw
    exact dif_neg (show (x,w) ∉ U from hw)

end Side
end Curvature.Initial.DiagonalCaps
