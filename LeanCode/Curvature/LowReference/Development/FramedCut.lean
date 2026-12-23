import Curvature.Coulomb.TimeRecord.Window.Verification
import Curvature.LowReference.CrossingCoefficients
import Curvature.Strategy.Provisional.FluxCut
import Curvature.Terminal.FrameCover

/-!
# The restriction of a framed development

For `st:low-reference:development`, item 3. The restriction of a framed development to `[0,s]`,
`0 < s ≤ a`, has the frame of the restricted slab. In the original labels the lapse, the metric and
the frame are the old ones, so the framed cover, the coefficient bounds, the phases and their chart
comparison restrict.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected

open Angular (Sphere)
open Coulomb.TimeRecord (Prefix cut_prefix framed_labels)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Restart.GraphSlab (interval)
open Strategy (Slab)
open Strategy.NormalGraph (SpaceData label_product)
open Strategy.Provisional (PhasePair cut slab_subset)
open Temporal (Leaf)
open Terminal (ChartComparison FramedCover FramedDevelopment spatialFrame)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

section Prefix

variable {S r : ℝ} {B : Framed S} {B' : Framed r} (h : Prefix B B')

/-- A framed cover restricts to every prefix with the same fields. -/
def coverPrefix (C : FramedCover B) : FramedCover B' :=
  (C.restrict h.mem).congr (B' := B') h.n h.g h.frame

/-- The phases restrict to every prefix with the same fields. -/
def phasePrefix (Q : PhasePair B) : PhasePair B' where
  u := Q.u
  smooth σ := (Q.cut h.mem).smooth σ
  equation σ q hq θ := by
    have hz : q ∈ slab r := ⟨hq,mem_univ _⟩
    have h₁ : ∀ f : Bel.ChartPoint → ℝ, B'.product.rate q f = (cut B h.mem).product.rate q f :=
      fun f => congrArg (fun y : ℝ => y⁻¹ * derivWithin (fun s => f (s,q.2)) (Icc 0 r) q.1) (h.n hz)
    have h₂ : ∀ f : Bel.ChartPoint → ℝ, B'.product.length q (B'.product.grad q f) =
        (cut B h.mem).product.length q ((cut B h.mem).product.grad q f) := fun f =>
      congrArg (fun G : X →L[ℝ] X →L[ℝ] ℝ => √(G (G.inverse (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℝ)
        (fun x => f (q.1,x)) q.2)) (G.inverse (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℝ)
          (fun x => f (q.1,x)) q.2)))) (h.g hz)
    rw [h₁,h₂]
    exact (Q.cut h.mem).equation σ q hq θ
  regular σ q hq θ := (Q.cut h.mem).regular σ q hq θ

/-- The chart comparison restricts with the same constant. -/
theorem comparisonPrefix {Q : PhasePair B} {C : ℝ} (hC : ChartComparison Q C) :
    ChartComparison (phasePrefix h Q) C where
  one_le := hC.one_le
  diffeomorphic σ t ht w := hC.diffeomorphic σ t ⟨ht.1,ht.2.trans h.le⟩ w
  compared σ t ht w x v := by
    rw [h.g (show (t,x) ∈ slab r from ⟨ht,mem_univ _⟩)]
    exact hC.compared σ t ⟨ht.1,ht.2.trans h.le⟩ w x v

include h in
/-- The coefficient bounds restrict with the same constants. -/
theorem boundsPrefix {l ν : ℝ}
    (hB : CoefficientBounds 0 S l ν B.leafMetric (fun t x => B.n (t,x)) (framedSecond B)) :
    CoefficientBounds 0 r l ν B'.leafMetric (fun t x => B'.n (t,x)) (framedSecond B') := by
  refine (hB.restrict B.length h.mem.1 (Icc_subset_Icc_right h.le)).congr (fun t ht => ?_)
    (fun t ht => ?_) fun t ht => ?_
  · exact funext fun x => h.g (show (t,x) ∈ slab r from ⟨ht,mem_univ _⟩)
  · exact funext fun x => h.n (show (t,x) ∈ slab r from ⟨ht,mem_univ _⟩)
  · refine funext fun x => ?_
    ext v w
    exact (Framed.product_k _ (t,x) v w).trans
      ((h.k (show (t,x) ∈ slab r from ⟨ht,mem_univ _⟩) v w).trans
        (Framed.product_k _ (t,x) v w).symm)

end Prefix

section Development

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F}
    (Q : FramedDevelopment ha d) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ a)

theorem cut_carrier (ha : 0 < a) (h₀ : 0 < s) (hs : s ≤ a) :
    (interval h₀).carrier ⊆ (interval ha).carrier := Icc_subset_Icc_right hs

/-- The restricted parametrization is a normal product of the restricted slab. -/
theorem cut_labels : NormalLapse.Product (V := X) A₄ (Q.slab.restrict h₀ hs).g
    (Q.slab.restrict h₀ hs).J (Q.slab.restrict h₀ hs).t
    (d.product.restrict (K := (interval h₀).toDomain) (cut_carrier ha h₀ hs)) := by
  let C := TimeCut.restrict d.space (K := (interval h₀).toDomain) (cut_carrier ha h₀ hs)
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
    (cut_carrier ha h₀ hs)
  letI := leafManifold (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
    (cut_carrier ha h₀ hs)
  have q := label_product h₀ (d.restrict (K := interval h₀) (cut_carrier ha h₀ hs))
    (d.smooth_restrict (K := interval h₀) (cut_carrier ha h₀ hs) Q.smooth)
  exact q

/-- In the labels the restricted slab has the old lapse, metric and frame. -/
theorem labels_prefix : Prefix Q.product
    (Optical.Lapse.Labels.framed (cut_labels Q h₀ hs) (Q.slab.restrict h₀ hs).setting) :=
  cut_prefix Q.slab (framed_labels Q) h₀ hs (cut_labels Q h₀ hs) fun z hz =>
    d.product.restrict_val (K := (interval h₀).toDomain) (cut_carrier ha h₀ hs) hz.1 z.2

/-- The restriction of a framed development to `[0,s]` with the frame of the restricted slab. -/
def framedCut :
    let C := TimeCut.restrict d.space (K := (interval h₀).toDomain) (cut_carrier ha h₀ hs)
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
      (cut_carrier ha h₀ hs)
    letI := leafManifold (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
      (cut_carrier ha h₀ hs)
    FramedDevelopment h₀ (d.restrict (K := interval h₀) (cut_carrier ha h₀ hs)) :=
  let C := TimeCut.restrict d.space (K := (interval h₀).toDomain) (cut_carrier ha h₀ hs)
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
    (cut_carrier ha h₀ hs)
  letI := leafManifold (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
    (cut_carrier ha h₀ hs)
  { smooth := d.smooth_restrict (K := interval h₀) (cut_carrier ha h₀ hs) Q.smooth
    admissible := Q.admissible.restrict (K := interval h₀) (cut_carrier ha h₀ hs)
    frame := (Q.slab.restrict h₀ hs).frame
    orthonormal := (Q.slab.restrict h₀ hs).orthonormal
    first := (Q.slab.restrict h₀ hs).first
    smooth_frame := (Q.slab.restrict h₀ hs).smooth
    cover := coverPrefix (labels_prefix Q h₀ hs) Q.cover }

include Q in
/-- The paths, comparisons, lapse bound and tails restrict to `[0,s]` with the same constants. -/
theorem crossing_cut {Λ ν : ℝ}
    (h : CrossingCoefficients d (Diffeomorph.refl S₃ X ∞) 0 a Λ ν) :
    let C := TimeCut.restrict d.space (K := (interval h₀).toDomain) (cut_carrier ha h₀ hs)
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
      (cut_carrier ha h₀ hs)
    letI := leafManifold (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
      (cut_carrier ha h₀ hs)
    CrossingCoefficients (d.restrict (K := interval h₀) (cut_carrier ha h₀ hs))
      (Diffeomorph.refl S₃ X ∞) 0 s Λ ν := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
    (cut_carrier ha h₀ hs)
  letI := leafManifold (t := t) (K := (interval h₀).toDomain) (J := (interval ha).toDomain)
    (cut_carrier ha h₀ hs)
  have h₁ := (crossing_framed ha d Q.smooth Q.frame Q.orthonormal Q.first Q.smooth_frame).mp h
  let Q' := framedCut Q h₀ hs
  exact (crossing_framed h₀ _ Q'.smooth Q'.frame Q'.orthonormal Q'.first Q'.smooth_frame).mpr
    ⟨Q'.admissible,h₀,Subset.rfl,boundsPrefix (labels_prefix Q h₀ hs) h₁.2.2.2⟩

/-- The framed cover of the restriction has the intersections of positive length with `[0,s]`, with
the same Fermi frames and logarithms. In particular an interval that is a neighbourhood of `s`
relative to `[0,a]` gives a relative neighbourhood of the new final time. -/
theorem cut_intervals (j : Fin Q.cover.N) (hj : Q.cover.left j < s) :
    ∃ i, (coverPrefix (labels_prefix Q h₀ hs) Q.cover).left i = Q.cover.left j ∧
      (coverPrefix (labels_prefix Q h₀ hs) Q.cover).right i = min (Q.cover.right j) s ∧
      ((coverPrefix (labels_prefix Q h₀ hs) Q.cover).interval i).F = (Q.cover.interval j).F ∧
      ((coverPrefix (labels_prefix Q h₀ hs) Q.cover).interval i).φ = (Q.cover.interval j).φ :=
  Q.cover.restrict_retains (labels_prefix Q h₀ hs).mem j hj

end Development

end Curvature.LowReference.Selected
