import Curvature.Terminal.ReferenceBuffer.Common
import Curvature.Terminal.ReferenceBuffer.StartFrame

/-!
# The framed restriction of the common product

Step 2 of the proof of Theorem `st:a20-reference-buffer:main`. The restriction of the common product
of a datum on `ℝ³` to `[0,L]`, `L ≤ p`, has the coefficient record with the same constants and the
same lapse and metric in the labels. If `(N + C L) exp(C L) ≤ γ₀(C_S,K)`, it has a smooth adapted
Coulomb frame with a framed cover, and this frame starts at `f₀`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Coulomb (formField)
open Coulomb.Buffer (transportCost)
open Coulomb.InitialFrame (SmallDatum initialFrame)
open Harmonic (X)
open Optical.Lapse (slab)
open Propagation (CutDevelopment)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "A₄" => 𝓡∂ 4

universe u

/-- A framed development over `[0,L]` of a pair on `ℝ³` together with its spacetime. -/
structure FramedSpace {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} (H : SpaceData g₀ k₀) (L : ℝ) where
  M : Type u
  [topology : TopologicalSpace M]
  [charts : ChartedSpace (EuclideanHalfSpace 4) M]
  [manifold : IsManifold (𝓡∂ 4) ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  positive : 0 < L
  g : BilinearField (𝓡∂ 4) M
  t : M → ℝ
  [leafCharts : ∀ s : interval positive, ChartedSpace X (Leaf (interval positive).toDomain t s)]
  [leafManifold : ∀ s : interval positive,
    IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval positive).toDomain t s)]
  ι : X → M
  F : ℝ × X → M
  development : Development H.datum (𝓡∂ 4) (interval positive) g t ι F
  framed : FramedDevelopment positive development

attribute [instance] FramedSpace.topology FramedSpace.charts FramedSpace.manifold
  FramedSpace.hausdorff FramedSpace.countable FramedSpace.leafCharts FramedSpace.leafManifold

/-- A coefficient record does not depend on the choice of the measurable structure, which is the
Borel structure. -/
theorem window_borel {D : MaximalData.{0}} {Λ₀ : ℝ} {C : InitialCoordinates D Λ₀} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    [T2Space M] [SecondCountableTopology M] [m : MeasurableSpace M] [hm : BorelSpace M]
    {J : Time.Forward} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D (𝓡∂ 4) J g t ι F} {s u : ℝ} {c : WindowConstants}
    (W : CoefficientWindow C d s u c) :
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    CoefficientWindow C d s u c := by
  obtain rfl : m = borel M := hm.measurable_eq
  exact W

variable {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {Λ₀ : ℝ}
    {hb : CartesianBounds g₀ k₀ Λ₀} {b p : ℝ} (Y : CutDevelopment.{0,u} H.datum b)
    {c : WindowConstants}

/-- **The framed restriction.** -/
theorem framed_restriction (W : CoefficientWindow (H.initialCoordinates hb) Y.dev 0 p c)
    (hp : p ≤ b) (hs : SmallDatum g₀ (formField k₀)) {N : ℝ}
    (hN : let Γ := Coulomb.rotational hs.riemannian.toSmoothMetric (initialFrame g₀)
      Coulomb.normH1 hs.riemannian Γ (Coulomb.cov hs.riemannian.toSmoothMetric Γ) ≤ N)
    {L : ℝ} (hL : 0 < L) (hLp : L ≤ p)
    (hγ : (N + transportCost c.C_S c.H * L) * Real.exp (transportCost c.C_S c.H * L) ≤
      Coulomb.windowThreshold c.C_S c.K) :
    ∃ S : FramedSpace.{u} H L,
      (letI : MeasurableSpace S.M := borel S.M
       haveI : BorelSpace S.M := ⟨rfl⟩
       CoefficientWindow (H.initialCoordinates hb) S.development 0 L c) ∧
      (∀ j x, spatialFrame S.framed.product j (0,x) = initialFrame g₀ j x) ∧
      (∀ z ∈ slab L, S.framed.product.n z =
        LowReference.chartLapse A₄ Y.g Y.t Y.F (H.initialCoordinates hb).x z.1 z.2) ∧
      (∀ z ∈ slab L, S.framed.product.g z =
        LowReference.chartMetric Y.dev (H.initialCoordinates hb).x z.1 z.2) ∧
      ∃ j : S.M → Y.Y, IsPrefix Y L S.g S.t S.ι S.F j := by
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
  obtain ⟨P,hP⟩ := framed_record W' hs hN hγ
  let S : FramedSpace.{u} H L := {
    M := Cut Y.t (interval hL).toDomain
    positive := hL
    g := A.metric Y.g
    t := restricted Y.t (interval hL).toDomain
    ι := Y.dev.cutInitial (interval hL)
    F := Y.dev.product.restrict (K := (interval hL).toDomain) hK
    development := d'
    framed := P }
  refine ⟨S,window_borel W',hP,fun z hz => ?_,fun z hz => ?_,Subtype.val,
    prefix_cut Y hL (hLp.trans hp)⟩
  · exact A.label_lapse Y.dev.space Y.dev.product hK ⟨z.1,hz.1⟩ z.2
  · have h := congrFun (A.label_metric Y.dev.space Y.dev.product hK ⟨z.1,hz.1⟩) z.2
    exact h.trans (congrFun (induced_refl _) z.2).symm

end Curvature.Terminal.ReferenceBuffer
