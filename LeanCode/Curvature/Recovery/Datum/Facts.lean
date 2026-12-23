import Curvature.Optical.SignedPhase.Areas
import Curvature.Optical.SignedPhase.Leaf
import Curvature.Recovery.Datum.Definition

/-!
# The claims in the definition of the reference forcing datum

For Definition `st:fd178-1:datum`. The arrays of the datum have measurable slice norms. For every
sign, angle and level the face over the cut is the short null slab of `st:short-null:fixed:charts`
with `∂_tΨ = nℓ` and comparison number `9K⁶`, and its measure is `n dt dA_t` with
`dA_t = √(det γ_t) dy`. Signed data for the entries of `B` on a larger interval restrict to signed
data of order zero on the cut, with the same labels, births and budgets, also if a birth precedes
the cut.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Angular (Sphere planeAt)
open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X)
open Optical.ShortNull (Strip)
open Strategy (Sign)

section Signed

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M}
  {t : M → ℝ} [MeasurableSpace M] {Φ : SignedPhases I g t} {μ : Measure M}
  {e : Fin 3 → ∀ p : M, TangentSpace I p} {J K : Set ℝ} {U U' : M → ℝ}

/-- The same signed data for an equal function. -/
def SignedData.congr (D : SignedData Φ μ e J K U) (h : U = U') : SignedData Φ μ e J K U' :=
  { D with
    smooth := h ▸ D.smooth
    identity := by
      rw [← h]
      exact D.identity }

end Signed

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} [MeasurableSpace M]

section Restrict

variable {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  {h : FramedSlab C J P j} {hJ : Long J} {K K' : ClosedCut J} {Φ : SignedPhases I g t}
  {κ : Type*} [Fintype κ] {U : M → κ → ℝ}

/-- Signed data for the entries of `U` on a larger cut give data of order zero on a smaller cut. -/
def FramedSlab.Witnesses.zero (D : h.Witnesses hJ K Φ U)
    (hK : Icc K'.left K'.right ⊆ Icc K.left K.right) : h.Witnesses hJ K' Φ (jet C 0 U) :=
  fun b => ((D b.2).restrict hK).congr (funext fun p => by
    rw [show b = (b.1,b.2) from rfl,jet_apply,List.ofFn_zero]
    rfl)

/-- The restricted data have the same labels, signs and births, also for births before the cut, and
the same total budget. -/
theorem FramedSlab.Witnesses.zero_spec (D : h.Witnesses hJ K Φ U)
    (hK : Icc K'.left K'.right ⊆ Icc K.left K.right) :
    (∀ b, (D.zero hK b).labels = (D b.2).labels ∧ HEq (D.zero hK b).birth (D b.2).birth ∧
      HEq (D.zero hK b).sign (D b.2).sign ∧ (D.zero hK b).budget = (D b.2).budget) ∧
    sizeP (some (D.zero hK)) = sizeP (some D) :=
  ⟨fun _ => ⟨rfl,HEq.rfl,HEq.rfl,rfl⟩,
    Fintype.sum_equiv (Equiv.uniqueProd κ (Fin 0 → Fin 3)) _ _ fun _ => rfl⟩

end Restrict

namespace FramedProduct

variable {a b Λ : ℝ} (P : FramedProduct C a b Λ)
include P

omit [MeasurableSpace M] in
theorem secondCountable : SecondCountableTopology M :=
  P.chart.embedding.secondCountableTopology

omit [MeasurableSpace M] in
theorem hausdorff : T2Space M := P.chart.embedding.t2Space

variable [BorelSpace M] (K : ClosedCut P.J) {κ : Type*} [Fintype κ] {U : M → κ → ℝ}

/-- The slice norms of smooth arrays are measurable in time. -/
theorem measurable_slices (hU : SmoothArray I U) (p : ℝ≥0∞) :
    Measurable ((P.slab.over K).slice p U) :=
  haveI := P.secondCountable
  P.slab.measurable_over K hU p

/-- The measure `dV = n dt dμ_t` over the cut, which is the measure of the signed data. -/
theorem lintegral_volume {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(P.slab.slabVolume P.long).restrict (t ⁻¹' Icc K.left K.right) =
      ∫⁻ s, ∫⁻ x, F ((P.slab.over K).map s x) *
        ENNReal.ofReal (lapse I g t ((P.slab.over K).map s x)) ∂(P.slab.over K).measure s
          ∂SliceMeasurable.timeMeasure K.interval :=
  haveI := P.secondCountable
  P.slab.lintegral_slabVolume P.long K hF

/-- The norm in `L^∞_{t,x}` bounds a smooth array at every point of a long cut, also at the caps. -/
theorem le_essTotal (hK : K.left < K.right) (hU : SmoothArray I U) {p : M}
    (hp : t p ∈ Icc K.left K.right) : ‖arrayNorm (U p)‖ₑ ≤ P.slab.essTotal K P.long U := by
  haveI := P.secondCountable
  rw [P.slab.essTotal_eq K P.long P.chart hK hU.continuous]
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (f := fun (s : K.interval) x =>
    ‖arrayNorm (U ((P.slab.over K).map s x))‖ₑ) ⟨t p,hp⟩ (P.chart.map p).2 le_rfl)
  exact congrArg (fun q => ‖arrayNorm (U q)‖ₑ) (P.leaf_map p (K.subset hp)).symm

end FramedProduct

namespace ForcingDatum

variable [BorelSpace M] {κ : ForcingConstants} {S : ℝ} {P : FramedProduct C 0 S κ.metric}
  {K : ClosedCut P.J} {B : Cartan.Potential I M} {Φ : FaceFamily I g t} {W : EntryData P K B Φ}
  {m : ℕ} {η : ℝ} (D : ForcingDatum P K B Φ W m η)
include D

omit [BorelSpace M] in
/-- Every triple of a sign, an angle and a level is the label of a face of the family. -/
theorem label_mem (x : Sign × Sphere × ℝ) : x ∈ Φ.labels := D.faces ▸ mem_univ x

/-- The face with the sign `σ`, the angle `θ` and the level `v` over the cut is a short null slab
with a transported chart `Ψ` of the constant `9K⁶` and `∂_tΨ = nℓ`. Its measure is `n dt dA_t`,
where the section area is `dA_t = √(det γ_t) dy` in the chart. -/
theorem face_chart (σ : Sign) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (v : ℝ) :
    let N := (D.phases σ).nullSlab θ e K.subset v D.long
    N.carrier = {p | t p ∈ Icc K.left K.right ∧ Φ.u σ (p,θ) = v} ∧
    (∀ z ∈ Strip K.left K.right, mfderivWithin 𝓘(ℝ,ℝ × Heat.Plane.X) I N.Ψ
      (Strip K.left K.right) z ((1,0) : ℝ × Heat.Plane.X) =
        lapse I g t (N.Ψ z) • Φ.generator σ θ (N.Ψ z)) ∧
    (∀ r ∈ Icc K.left K.right, P.slab.sectionArea P.long Φ (σ,θ,v) r = N.areaAt r) ∧
    P.slab.faceMeasure P.long Φ K (σ,θ,v) = N.nullMeasure := by
  haveI := P.secondCountable
  intro N
  have hc : N.carrier = {p | Φ.u σ (p,θ) = v ∧ t p ∈ Icc K.left K.right} :=
    Set.ext fun p => and_comm
  exact ⟨rfl,fun z hz => (D.phases σ).chart_velocity θ e K.subset D.long hz,
    fun r hr => Coarea.SignedPhase.sectionArea_chart _ N hc K.subset hr,
    Coarea.SignedPhase.face_chart _ N hc K.subset⟩

end ForcingDatum

end Curvature.Recovery
