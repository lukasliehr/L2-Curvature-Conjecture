import Curvature.Strategy.Provisional.AngularData
import Curvature.Strategy.Provisional.CapBounds
import Curvature.Strategy.Provisional.Ordinary.FixedCharts
import Curvature.Strategy.Provisional.Ordinary.LapseBounds
import Curvature.Strategy.Provisional.Ordinary.Qualitative
import Curvature.Optical.FixedFace.Ordinary.Data

/-!
# Records for the improved optical estimates

Definition `st:fd152-4:face-records`. The constants and the heat profiles are fixed first. The
record of a prefix with inputs of sizes `(m,η)` consists of the normal record at the distortion
bound `d₀`, the qualitative records with the two charts of comparison `D`, the three broad rows
with right side `C_br η`, the angular data with `A_seed`, the closeness of the angular labels and
of the null lapse to the flat ones, the improved bounds on the plus cap, the cap bounds, the lapse
data and lapse bounds, the ordinary face data in the angular coordinates and the ordinary bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical
open Optical.NormalData (Event Sign plus)
open Optical.NormalizedPhase (join)

/-- The operator norm of the difference of a form and the inner product of a Euclidean space. -/
def innerDefect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ := ‖B - (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖

theorem innerDefect_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : 0 ≤ innerDefect B :=
  norm_nonneg (B - (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))

section Defects
variable {S Λ : ℝ} (T : TransportedDatum S) (σ : Sign) (p : Event) (θ : Sphere)

/-- The operator norm of `G - g_{S²}` on the round tangent space, where `G = g(d_ωV,d_ωV)` at a
fixed point of the slab. -/
def gramDefect : ℝ := innerDefect (angularGram T σ p θ)

/-- The size `|b-1| + |d_ωb| + ‖G - g_{S²}‖`. -/
def frameDefect : ℝ :=
  |T.b σ p θ - 1| + ‖angularD (fun ν => T.b σ p ν) θ‖ + gramDefect T σ p θ

/-- The size `|log b| + |d_ω log b| + ‖G - g_{S²}‖`. -/
def logDefect : ℝ :=
  |Real.log (T.b σ p θ)| + ‖angularD (fun ν => Real.log (T.b σ p ν)) θ‖ + gramDefect T σ p θ

variable {T σ θ} in
/-- The full pulled-back slice metric differs from the identity by at most r in the operator norm of
the Euclidean label space. -/
def FaceChart.NearIdentity (C : FaceChart T σ θ) (r : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ q v w : FaceLabels,
    |C.metric (t,q) v w - (v.1*w.1 + inner ℝ v.2 w.2)| ≤ r * (‖join v‖ * ‖join w‖)

end Defects

/-- The constants and profiles fixed in `st:fd152-4:face-records`. -/
structure RecordConstants where
  /-- the bound `d₀` of the distortion -/
  distortion : ℝ
  /-- the constant `C_br` of the broad rows -/
  broad : ℝ
  /-- the comparison `D` of the two charts -/
  chart : ℝ
  /-- the constant `A_seed` of the angular data -/
  seed : ℝ
  /-- the constant `C_cap` on the plus cap -/
  cap : ℝ
  /-- the constant `C_b` in the angular labels -/
  label : ℝ
  /-- the constant `C` of the cap bounds -/
  initial : ℝ
  /-- the constant `C_ℓ` of the lapse bounds -/
  lapse : ℝ
  /-- the constant `C_o` of the ordinary bounds -/
  ordinary : ℝ
  /-- the constant `K_o` of the ordinary face data -/
  face : ℝ
  profiles : Heat.Profiles
  distortion_nonneg : 0 ≤ distortion
  one_broad : 1 ≤ broad
  one_chart : 1 ≤ chart
  one_seed : 1 ≤ seed
  one_cap : 1 ≤ cap
  one_label : 1 ≤ label
  one_initial : 1 ≤ initial
  one_lapse : 1 ≤ lapse
  one_ordinary : 1 ≤ ordinary
  one_face : 1 ≤ face

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

/-- The comparison `2e^{2d₀}` of the normal record. -/
abbrev RecordConstants.normal (k : RecordConstants) : ℝ := prefixConstant k.distortion

/-- **Definition** `st:fd152-4:face-records`. -/
structure FaceRecords (k : RecordConstants) (I : Inputs P D hs S d z) where
  normal : NormalRecord I k.distortion
  labels : I.Qualitative normal.comparison
  comparison : labels.toPrefixLabels.Comparison k.chart
  rays : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    rayRow I.transported σ θ v S ≤ ENNReal.ofReal (k.broad * z.η)
  energies : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    energyRow I.transported σ θ v S ≤ ENNReal.ofReal (k.broad * z.η)
  shear : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    shearRow I.transported σ θ v S ≤ ENNReal.ofReal (k.broad * z.η)
  angular : AngularRecord I k.seed
  metric : ∀ (σ : Sign) (θ : Sphere), (labels.angularChart σ θ).NearIdentity (k.label * z.η)
  frame : ∀ (σ : Sign) (y : Event), y.1 ∈ Icc 0 S → ∀ θ : Sphere,
    frameDefect I.transported σ y θ ≤ k.label * z.η
  plus_cap : ∀ (x : Space) (θ : Sphere),
    logDefect I.transported plus (0,x) θ ≤ k.cap * D.d.η.toReal
  caps : CapBounds labels.toLabelCharts k.profiles D.d.η.toReal k.initial
  unit : 32 * z.m ≤ 1
  lapse : I.LapseBounded k.lapse
  threshold : max (32 * z.m) z.η ≤ Lapse.provisionalThreshold k.normal
  face_comparison : ∀ (σ : Sign) (θ : Sphere), (labels.angularChart σ θ).Comparison k.face
  faces : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), FixedFace.OrdinaryFace
    (I.fixedCharts normal.comparison (a := max (32 * z.m) z.η)
      ⟨z.η_mem.1.le.trans (le_max_right _ _),max_le unit z.unit⟩
      ((mul_le_mul_of_nonneg_right array_factor z.m_mem.1.le).trans (le_max_left _ _)) threshold
      (labels.angularChart σ θ) (labels.angular σ θ) (fun _ => rfl) (face_comparison σ θ) k.one_face
      le_rfl) v S (k.broad * z.η)
  ordinary : I.Ordinary (hc := normal.comparison) labels.toPrefixLabels k.ordinary

namespace FaceRecords

variable {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I)

/-- The lapse data of size `32m` on the same product. -/
def lapseData : Lapse.Data S k.normal (32 * z.m) :=
  I.lapseData F.normal.comparison ⟨mul_nonneg (by norm_num) z.m_mem.1.le,F.unit⟩
    (mul_le_mul_of_nonneg_right array_factor z.m_mem.1.le)

include F in
/-- The null lapse is within `C_b η` of one, its angular derivative and the Gram defect have the
same bound. -/
theorem frame_bounds (σ : Sign) {y : Event} (hy : y.1 ∈ Icc 0 S) (θ : Sphere) :
    |I.transported.b σ y θ - 1| ≤ k.label * z.η ∧
      ‖angularD (fun ν => I.transported.b σ y ν) θ‖ ≤ k.label * z.η ∧
        gramDefect I.transported σ y θ ≤ k.label * z.η := by
  have h := F.frame σ y hy θ
  have h₁ := abs_nonneg (I.transported.b σ y θ - 1)
  have h₂ := norm_nonneg (angularD (fun ν => I.transported.b σ y ν) θ)
  have h₃ : 0 ≤ gramDefect I.transported σ y θ := innerDefect_nonneg _
  rw [frameDefect] at h
  exact ⟨by linarith,by linarith,by linarith⟩

end FaceRecords

end Curvature.Strategy.Provisional
