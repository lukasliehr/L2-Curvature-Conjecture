import Curvature.Coulomb.TimeRecord.Window.Verification
import Curvature.Terminal.ReferenceBuffer.Frame
import Curvature.Terminal.ReferenceBuffer.LabelTests

/-!
# The potential and the initial estimate on one framed interval

Steps 2 and 3 of the proof of Theorem `st:a20-reference-buffer:main`. The coefficient record of a
development on `[0,a]` satisfies the hypotheses of Lemma `st:a20-reference-buffer:qualitative` for
every framed cover, which supplies the smooth slice-normalized potential B with the paths of the
connection. The framed product is the vacuum normal chart of the record. If the frame starts at
`f₀`, Proposition `st:preliminaries:reference-initial:bounds` applies to this chart, the adapted
frame and the potential B in the labels, and bounds the sum `N_init` of the eleven norms by the
weighted size of the datum.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Connection.Temporal (SlabFrame VacuumChart shapeTrace)
open Coulomb (formField)
open Coulomb.Initial (leafGram startTime)
open Coulomb.InitialFrame (chartSize initialFrame initialOutput)
open Coulomb.TimeRecord (WindowConclusion WindowInput framed_labels framed_window)
open Harmonic (X)
open LowReference (arrayField framedSecond)
open LowReference.Selected (initialSum)
open Optical.Lapse (Framed slab)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart.GraphSlab (interval)
open Sobolev (classicalGradient)
open Strategy.NormalGraph (SpaceData)
open Strategy.Provisional (PhasePair)
open Temporal (Leaf)

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

section Record

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F} {Λ₀ : ℝ}
    {hb : CartesianBounds g₀ k₀ Λ₀} {c : WindowConstants}
    (W : CoefficientWindow (H.initialCoordinates hb) d 0 a c) (P : FramedDevelopment ha d)

include W in
/-- The record in the labels `ℝ³`. -/
theorem record_crossing :
    LowReference.CrossingCoefficients d (Diffeomorph.refl 𝓘(ℝ,X) X ∞) 0 a c.Λ c.ν :=
  W.toCrossingCoefficients

include W in
/-- The coefficients of the framed product. -/
theorem record_bounds : LowReference.CoefficientBounds 0 a c.Λ c.ν P.product.leafMetric
    (fun s x => P.product.n (s,x)) (framedSecond P.product) :=
  ((LowReference.crossing_framed ha d P.smooth P.frame P.orthonormal P.first P.smooth_frame).mp
    (record_crossing W)).2.2.2

include W in
/-- **The potential of a record.** On every framed cover of a coefficient record on `[0,a]` the
smooth slice-normalized potential exists, with the frame and connection paths. -/
theorem record_potential (Q : PhasePair P.product) :
    ∃ V : Fin 3 × Strategy.Pair → M → ℝ, WindowConclusion P Q V :=
  framed_window P Q (WindowInput.of_bounds (record_bounds W P))

/-- The product of the record is the framed product. -/
theorem record_slab : W.slab = P.product.slabMetric := by
  have key : ∀ S S' : SlabMetric (Time.Domain.closedInterval ha), S.n = S'.n → S.h = S'.h →
      S = S' := by
    rintro ⟨n,h,_,_,_,_,_⟩ ⟨n',h',_,_,_,_,_⟩ (rfl : n = n') (rfl : h = h')
    rfl
  exact key _ _ (funext fun z => (label_fields W z).1) (funext fun z => (label_fields W z).2)

include W in
/-- The framed product is a vacuum normal chart. -/
theorem framed_chart :
    (∀ p ∈ P.product.slabMetric.slab, P.product.slabMetric.n p ≤ 1) ∧
      P.product.slabMetric.lorentzian.toSmoothMetric.Vacuum ∧
      ∀ p ∈ P.product.slabMetric.slab, shapeTrace P.product.slabMetric p = 0 := by
  have key : ∀ S : SlabMetric (Time.Domain.closedInterval ha), W.slab = S →
      (∀ p ∈ S.slab, S.n p ≤ 1) ∧ S.lorentzian.toSmoothMetric.Vacuum ∧
        ∀ p ∈ S.slab, shapeTrace S p = 0 := by
    rintro _ rfl
    exact ⟨(recordChart W).lapse_le,(recordChart W).vacuum,(recordChart W).maximal⟩
  exact key _ (record_slab W P)

/-- This chart is the chart of the record. -/
theorem chart_eq (h₁ : ∀ p ∈ P.product.slabMetric.slab, P.product.slabMetric.n p ≤ 1)
    (h₂ : P.product.slabMetric.lorentzian.toSmoothMetric.Vacuum)
    (h₃ : ∀ p ∈ P.product.slabMetric.slab, shapeTrace P.product.slabMetric p = 0) :
    (⟨a,ha,P.product.slabMetric,h₁,h₂,h₃⟩ : VacuumChart) = recordChart W := by
  have key : ∀ (S : SlabMetric (Time.Domain.closedInterval ha)) (_ : W.slab = S)
      (h₁ : ∀ p ∈ S.slab, S.n p ≤ 1) (h₂ : S.lorentzian.toSmoothMetric.Vacuum)
      (h₃ : ∀ p ∈ S.slab, shapeTrace S p = 0),
      (⟨a,ha,S,h₁,h₂,h₃⟩ : VacuumChart) = recordChart W := by
    rintro _ rfl _ _ _
    rfl
  exact key _ (record_slab W P) h₁ h₂ h₃

end Record

/-- The weighted size `‖g₀ - e‖_{H²_{-1/2}} + ‖k₀‖_{H¹_{-3/2}}` of a pair on `ℝ³`. -/
def pairSize (g₀ k₀ : BilinearField 𝓘(ℝ,X) X) : ℝ≥0∞ :=
  Elliptic.ReferenceChart.weighted 2 (-1/2) (fun x => components g₀ x - 1) +
    Elliptic.ReferenceChart.weighted 1 (-3/2) (components k₀)

/-- **The initial estimate.** The threshold `d_B` and the constant `C_B` are absolute. For every
framed development on `[0,a]` with a coefficient record and a frame that starts at `f₀`, the
potential B satisfies `N_init ≤ C_B d` if the weighted size d of the datum is at most `d_B`. -/
theorem framed_initial : ∃ d_B C_B : ℝ, 0 < d_B ∧ 0 < C_B ∧
    ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
      [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
      [BorelSpace M] {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
      [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
      [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
      {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
      {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F} {Λ₀ : ℝ}
      {hb : CartesianBounds g₀ k₀ Λ₀} {c : WindowConstants}
      (_ : CoefficientWindow (H.initialCoordinates hb) d 0 a c) (P : FramedDevelopment ha d)
      {Q : PhasePair P.product} {V : Fin 3 × Strategy.Pair → M → ℝ} (_ : WindowConclusion P Q V),
      (∀ j x, spatialFrame P.product j (0,x) = initialFrame g₀ j x) →
      pairSize g₀ k₀ ≤ ENNReal.ofReal d_B →
      initialSum P.slab V ≤ ENNReal.ofReal C_B * pairSize g₀ k₀ := by
  obtain ⟨d_B,C_B,hd,hC,h⟩ := Coulomb.InitialFrame.reference_initial
  refine ⟨d_B,C_B,hd,hC,?_⟩
  intro M _ _ _ _ _ _ _ a ha g t _ _ g₀ k₀ H ι F d Λ₀ hb c W P Q V hV hE hs
  obtain ⟨h₁,h₂,h₃⟩ := framed_chart W P
  let D : VacuumChart := ⟨a,ha,P.product.slabMetric,h₁,h₂,h₃⟩
  have hD : D = recordChart W := chart_eq W P h₁ h₂ h₃
  have e₁ : (H.initialCoordinates hb).g = g₀ := induced_refl g₀
  have e₂ : (H.initialCoordinates hb).k = k₀ := induced_refl k₀
  have hm : P.product.Maximal := Optical.Lapse.Labels.maximal
  have hf : SlabFrame P.product.slabMetric (spatialFrame P.product) := spatial_slab P.product
  have hsize : chartSize D = pairSize g₀ k₀ := by
    rw [hD,record_size W,e₁,e₂]
    rfl
  obtain ⟨c₁,c₂,c₃⟩ := record_classes W
  have hG : leafGram D.space 0 = components (H.initialCoordinates hb).g := by
    rw [hD]
    exact (record_arrays W).1
  have h₀ : (0:ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha.le
  have key : ∀ C : Connection.Setting A P.product.field (cutClock P.product.times),
      C = Framed.setting hm → C.Coulomb ∧
      MemLp (fun x : X => C.temporalEntries (startTime D,x)) 6 volume ∧
      MemLp (classicalGradient fun x : X => C.temporalEntries (startTime D,x)) 2 volume := by
    rintro _ rfl
    have hT := temporal_memberships P.product (r := 0)
      ⟨(hV.paths.temporal.borel 0 h₀).aestronglyMeasurable,hV.paths.temporal.finite 0 h₀⟩ (by
        obtain ⟨G,-,hG⟩ := hV.paths.temporal_gradient 0
        exact (Lp.memLp _).ae_eq (hG 0 h₀))
    have hr : (fun x : X => (Framed.setting hm).temporalEntries (startTime D,x)) =
        fun x : X => arrayField (fun k : Unit × Strategy.Pair => P.product.pairs₀ k.2) (0,x) :=
      funext fun x => Optical.Lapse.Framed.setting_temporalEntries _
    rw [hr]
    exact ⟨Optical.Lapse.Framed.setting_coulomb.mpr P.cover.coulomb,hT⟩
  have hset : Connection.Temporal.VacuumChart.setting (V := D) hf = Framed.setting hm :=
    setting_framed P.product hf hm h₃
  obtain ⟨k₁,k₂,k₃⟩ := key _ hset
  have hb₁ := record_bounds W P
  have htests : Connection.Temporal.VacuumChart.CurlTests (V := D) hf
      (arrayField fun k z => V k (F z)) := by
    have key' : ∀ C : Connection.Setting A P.product.field (cutClock P.product.times),
        C = Framed.setting hm → ∀ (s : P.product.times) (i : Fin 3) (ab : Strategy.Pair)
          (v : X → ℝ), ContDiff ℝ ∞ v → HasCompactSupport v →
          ∫ x, inner ℝ (euclideanOperator (Elliptic.ScalarChart.q
              (leafGram P.product.slabMetric s) x)
            (classicalGradient (fun y : X => arrayField (fun k z => V k (F z)) (s.val,y) (i,ab))
              x)) (classicalGradient v x) =
          ∫ x, Elliptic.ScalarChart.ρ (leafGram P.product.slabMetric s) x *
            (∑ j, ∑ l, WeylArray.epsilon i j l * C.d
              (fun q => C.spatialEntries q (l,ab)) (s,x) j) * v x := by
      rintro _ rfl s i ab v hv hk
      exact label_tests (framed_labels P) hm hV.potential hb₁.one_le hb₁.comparable s i ab hv hk
    exact key' _ hset
  have henergy : ∀ k : Fin 3 × Strategy.Pair,
      MemLp (fun x : X => arrayField (fun k z => V k (F z)) (0,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X => arrayField (fun k z => V k (F z)) (0,x) k) 2
        volume ∧
      MemLp (fun x : X => (Connection.Temporal.VacuumChart.setting (V := D) hf).timeArray
        (arrayField (fun k z => V k (F z)) ∘ incl) (startTime D,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X =>
        (Connection.Temporal.VacuumChart.setting (V := D) hf).timeArray
          (arrayField (fun k z => V k (F z)) ∘ incl) (startTime D,x) k) 2 volume := by
    intro k
    rw [hset]
    exact label_energies (framed_labels P) hm hV.potential (startTime D) k (hV.energy 0 h₀ k)
  have hstart : ∀ i x, spatialFrame P.product i (0,x) =
      initialFrame (Coulomb.InitialFrame.chartMetric D) i x := by
    intro i x
    rw [hE i x,hD,(record_initial W).1,e₁]
  have hlapse : Tendsto (fun x : X => D.space.n (0,x)) (cocompact X) (𝓝 1) := by
    rw [hD]
    exact record_lapse W
  obtain ⟨-,-,hN⟩ := h D hlapse (hsize.trans_le hs) (hG ▸ c₁) (by rw [hG]; exact c₂)
    (by rw [hG]; exact c₃) (spatialFrame P.product) hf k₁ hstart k₂ k₃
    (arrayField fun k z => V k (F z))
    (label_array_smooth (framed_labels P) hV.potential.smooth) htests henergy
  rw [hsize] at hN
  exact (output_eq (framed_labels P) hV.potential.smooth h₁ h₂ h₃ hf).symm.trans_le hN

end Curvature.Terminal.ReferenceBuffer
