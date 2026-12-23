import Curvature.Terminal.ReferenceBuffer.CutFrame

/-!
# The framed cut of a recorded development

For `st:a20-reference-supplier:crossing`, step 3. A framed product on `[0,L]` with a framed cover
has the lapse and the metric of a coefficient record in the labels. Then the admissible cut of the
development at L is a framed development with this frame, and it has the coefficient record on
`[0,L]` with the same constants.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

open Bel (ChartPoint)
open Coulomb.TimeRecord (Prefix)
open Harmonic (X)
open NormalLapse.Product (G)
open Optical.Lapse (Framed slab)
open Propagation (CutDevelopment)
open ReferenceBuffer (FramedSpace cut_window prefix_carrier window_borel)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "A₄" => 𝓡∂ 4

universe u

variable {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {Λ₀ : ℝ}
    {hb : CartesianBounds g₀ k₀ Λ₀} {b p : ℝ} (Y : CutDevelopment.{0,u} H.datum b)
    {c : WindowConstants}

/-- **The framed cut.** -/
theorem framed_cut (W : CoefficientWindow (H.initialCoordinates hb) Y.dev 0 p c) (hp : p ≤ b)
    {L : ℝ} (hL : 0 < L) (hLp : L ≤ p) (B : Framed L) (hn : EqOn B.n W.slab.n (slab L))
    (hg : EqOn B.g W.slab.h (slab L)) (k : FramedCover B) :
    ∃ S : FramedSpace.{u} H L,
      (letI : MeasurableSpace S.M := borel S.M
       haveI : BorelSpace S.M := ⟨rfl⟩
       CoefficientWindow (H.initialCoordinates hb) S.development 0 L c) ∧
      Prefix B S.framed.product := by
  have hK : (interval hL).carrier ⊆ Y.J.carrier := prefix_carrier Y hL (hLp.trans hp)
  let A := TimeCut.restrict Y.dev.space (K := (interval hL).toDomain) hK
  letI := A.charts
  letI := A.manifold
  letI := leafCharts (t := Y.t) (K := (interval hL).toDomain) (J := Y.J.toDomain) hK
  letI := leafManifold (t := Y.t) (K := (interval hL).toDomain) (J := Y.J.toDomain) hK
  let d' := Y.dev.restrict (K := interval hL) hK
  have W₁ : CoefficientWindow (H.initialCoordinates hb) Y.dev 0 L c :=
    W.restrict hL (Icc_subset_Icc_right hLp)
  have W' : CoefficientWindow (H.initialCoordinates hb) d' 0 L c :=
    cut_window Y.dev hK W₁ Subset.rfl
  have hn' : ∀ z ∈ slab L, B.n z = lapse A₄ (A.metric Y.g)
      (restricted Y.t (interval hL).toDomain)
      (Y.dev.product.restrict (K := (interval hL).toDomain) hK z) := fun z hz =>
    (hn hz).trans ((W.slab_fields z).1.trans
      (A.label_lapse Y.dev.space Y.dev.product hK ⟨z.1,hz.1⟩ z.2).symm)
  have hg' : ∀ z ∈ slab L, B.g z = G A₄ (A.metric Y.g)
      (Y.dev.product.restrict (K := (interval hL).toDomain) hK) z.1 z.2 := fun z hz =>
    (hg hz).trans ((W.slab_fields z).2.trans ((congrFun (induced_refl _) z.2).trans
      (congrFun (A.label_metric Y.dev.space Y.dev.product hK ⟨z.1,hz.1⟩) z.2).symm))
  let S : FramedSpace.{u} H L := {
    M := Cut Y.t (interval hL).toDomain
    positive := hL
    g := A.metric Y.g
    t := restricted Y.t (interval hL).toDomain
    ι := Y.dev.cutInitial (interval hL)
    F := Y.dev.product.restrict (K := (interval hL).toDomain) hK
    development := d'
    framed := .ofLabels (hd := W'.smooth) W'.admissible B hn' hg' k }
  have h (z : ChartPoint) (hz : z ∈ slab L) :=
    FramedDevelopment.ofLabels_product (hd := W'.smooth) W'.admissible B hn' hg' k hz
  exact ⟨S,window_borel W',⟨le_rfl,fun z hz => (h z hz).1,fun z hz => (h z hz).2.1,
    fun μ z hz => congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => b μ) (h z hz).2.2⟩⟩

end Curvature.Terminal.ReferenceCrossing
