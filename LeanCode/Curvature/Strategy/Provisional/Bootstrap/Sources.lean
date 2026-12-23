import Curvature.Strategy.FaceRecords.Traces
import Curvature.Strategy.Provisional.Bootstrap.Scalar
import Curvature.Strategy.Provisional.Bootstrap.Splittings

/-!
# The primitive of `nρ` in the graph labels

For `st:fd152-4:bootstrap`. On a face of the sharp prefix the scalar pair of `st:a16-sharp:main` has
the source `(nρ,nσ)` in the graph labels. Its first components give the primitive data of
`st:fd149-2:curvature-data`. The source agrees with the one of the signed faces of every face record
with the same labels.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

attribute [local instance] Curvature.Time.Domain.charts Curvature.Time.Domain.manifold

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry (PositivePhase)
open Optical.FixedFace.Traces (Primitive)
open Optical.Lapse (Framed UniformProduct slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### The source in the graph labels -/

section Labels
variable {S Λ : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

/-- The source `nρ` of the scalar primitive in the graph labels of the face of level c. -/
def PrefixLabels.source (L : PrefixLabels h o) (σ : Sign) (θ : Sphere) (c : ℝ) (z : ℝ × R₂) : ℝ :=
  T.slab.n ((L.graphChart σ θ).face c z) * (T.phase σ).rho ((L.graphChart σ θ).face c z) θ

end Labels

namespace PrefixLabels.SharpInputs

variable {S Λ D d : ℝ} {G : Geometry S d} {h : UniformDatum G.transported Λ}
  {o : G.transported.slab.Oriented} {L : PrefixLabels h o} {p : Profiles}
  {C C_o C_ℓ a m η r K : ℝ} (I : L.SharpInputs p D C C_o C_ℓ a m η r) (hK : 1 ≤ K)
  (F : Sharp.Cutoff) (hη : 0 < η)
  (hl : r + η ≤ Optical.Bootstrap.threshold (sharpCost Λ D K C C_o C_ℓ))
  (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The first component of the scalar datum of the selected face is `nρ` in the graph labels. -/
theorem face_datum {z : ℝ × R₂} (hz : z ∈ ClosedData.cylinder 0 S R₂) :
    Optical.Bootstrap.GraphPair.scalarDatum (I.face hK F hη hl σ θ c) z 0 = L.source σ θ c z :=
  congrArg (G.transported.slab.n ((L.graphChart σ θ).face c z) * ·)
    (L.rho_eq I.comparison σ θ c hz)

/-- The scalar pair on a face of the sharp prefix gives the primitive data of `nρ`. -/
theorem face_primitive {B : ℝ} (H : ∃ W D w₀ E w d e, Optical.Bootstrap.GraphPair.Solution
    (I.face hK F hη hl σ θ c) B W D w₀ E w d e) :
    ∃ Q : Primitive S (L.source σ θ c), Q.size ≤ ENNReal.ofReal (B*η) := by
  obtain ⟨W,D,w₀,E,w,d,e,H⟩ := H
  exact ⟨H.first.congr fun z hz => I.face_datum hK F hη hl σ θ c
    ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩,H.first_size⟩

end PrefixLabels.SharpInputs

/-! ### The source of the signed faces -/

variable {S d : ℝ} {c : Extension.Classical.Choices} {A₁ : Extension.Classical.Setup c}
    {p : Parameters A₁} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z} {Λ K₀ : ℝ}

/-- The curvature component `ρ` of a signed face is the one of the transported phase. -/
theorem AngularRecord.link_rho (R : AngularRecord I K₀) (hc : Compared I.toFramed Λ) (σ : Sign)
    (θ : Sphere) (q : I.times × Space) :
    (R.signedFaces hc).rho σ θ q = (I.transported.phase σ).rho (incl q) θ := by
  have hp : (incl q).1 ∈ Icc 0 S := (Framed.incl_slab q).1
  have hN := I.transported.phase_N (σ := σ) (θ := θ) hp
  have hB : dι q ((R.signedFaces hc).B σ θ q) = (I.transported.phase σ).B (incl q) θ :=
    (R.link_B hc σ θ q).trans (congrArg (I.T (incl q) - ·) hN.symm)
  have hL : dι q ((R.signedFaces hc).L σ θ q) = (I.transported.phase σ).L (incl q) θ :=
    (R.link_L hc σ θ q).trans (congrArg (I.T (incl q) + ·) hN.symm)
  have h₁ : (I.uniform hc).four q ((R.signedFaces hc).B σ θ q) ((R.signedFaces hc).L σ θ q)
      ((R.signedFaces hc).B σ θ q) ((R.signedFaces hc).L σ θ q) = I.toFramed.four (incl q)
        (dι q ((R.signedFaces hc).B σ θ q)) (dι q ((R.signedFaces hc).L σ θ q))
        (dι q ((R.signedFaces hc).B σ θ q)) (dι q ((R.signedFaces hc).L σ θ q)) :=
    Framed.field_four q _ _ _ _
  have h₂ : (I.transported.phase σ).rho (incl q) θ = (1/4) * I.toFramed.four (incl q)
      ((I.transported.phase σ).B (incl q) θ) ((I.transported.phase σ).L (incl q) θ)
      ((I.transported.phase σ).B (incl q) θ) ((I.transported.phase σ).L (incl q) θ) :=
    congrArg ((1/4:ℝ) * ·) (I.toFramed.product_four _ _ _ _ _)
  rw [SignedFaces.rho,h₁,hB,hL,h₂]
  ring

/-- The source of the signed faces of a face record is `nρ` in its graph labels. -/
theorem FaceRecords.source_eq {k : RecordConstants} (F : FaceRecords k I) (σ : Sign) (θ : Sphere)
    (v : ℝ) {y : ℝ × R₂} (hy : y ∈ ClosedData.cylinder 0 S R₂) :
    F.source σ θ v y = F.labels.toPrefixLabels.source σ θ v y := by
  have hi : incl ((F.labels.graphChart σ θ).point v y) = (F.labels.graphChart σ θ).face v y :=
    (F.labels.graphChart σ θ).incl_point v hy
  have h₁ : F.source σ θ v y = (I.uniform F.normal.comparison).n
      (incl ((F.labels.graphChart σ θ).point v y)) * (I.transported.phase σ).rho
        (incl ((F.labels.graphChart σ θ).point v y)) θ :=
    congrArg₂ (· * ·) ((I.uniform F.normal.comparison).lapse_eq _)
      (F.angular.link_rho F.normal.comparison σ θ _)
  rw [h₁,hi]
  rfl

end Curvature.Strategy.Provisional
