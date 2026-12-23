import Curvature.Aggregation.CapInputs.SingleCap
import Curvature.Aggregation.PrefixData.Angular.Centre
import Curvature.Aggregation.PrefixData.Angular.Classes

/-!
# The caps of the transport data as cap operators of the records

For `st:fd147-3:rays`. On a product with the same increasing phase the signed cap `A_ν^k[G;h_a]` of
the transport data, in the orthonormal frame of the record, is the cap operator of the record at
the class of `η_ν h_a` and the amplitude `G w^{⊗k}`. By Fubini this holds at every point of the
closed slab, the time faces included, for every real symbol which is continuous in the angle. The
length does not depend on the frame.
-/

open MeasureTheory Module Set
open scoped ENNReal Manifold
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (AngularCap SamePhase SameSlab)
open Optical.NormalData (Event)
open Spectral (angularMul synthesis synthesis_angular_weight synthesis_cap)
open TransportCap (Cap SliceFrame Transport)

/-- The smooth orthonormal frame of a buffer is a Borel frame of every product with the same
slices. -/
theorem exists_same_frame {J : Time.Domain} {D D' : NormalSlab J Space Space}
    (hD : SameSlab D D') (F : Buffer.SliceFrame D') : ∃ e : SliceFrame D,
      ∀ q : Event, q.1 ∈ J.carrier → ∀ i, e.basis q i = F.E i q := by
  classical
  let u (q : Event) : Basis (Fin 3) ℝ Space :=
    if hq : q.1 ∈ J.carrier then (F.exists_basis_at hq).choose
    else (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hu (q : Event) (hq : q.1 ∈ J.carrier) (i : Fin 3) : u q i = F.E i q := by
    simp only [u,dif_pos hq]
    exact (F.exists_basis_at hq).choose_spec.1 i
  refine ⟨⟨u,fun q hq i k => ?_,fun i χ hχ => ?_⟩,hu⟩
  · change D.slice q (u q i) (u q k) = _
    rw [hD.slice hq,hu q hq,hu q hq]
    exact F.ortho q hq i k
  · have h₁ : ContinuousOn (F.E i) (J.carrier ×ˢ (univ : Set Space)) :=
      continuous_snd.comp_continuousOn (Buffer.vector_contDiff (F.smooth i)).continuousOn
    have h₂ : Measurable fun q : ↥(J.carrier ×ˢ χ.source) => F.E i q :=
      (h₁.mono (prod_mono subset_rfl (subset_univ _))).restrict.measurable
    have h₃ : Measurable fun q : ↥(J.carrier ×ˢ χ.source) => fderiv ℝ χ q.val.2 :=
      (measurable_fderiv ℝ χ).comp (measurable_snd.comp measurable_subtype_coe)
    have h₄ : Measurable fun q : ↥(J.carrier ×ˢ χ.source) => fderiv ℝ χ q.val.2 (F.E i q) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (h₃.prodMk h₂)
    refine (congrArg Measurable (funext fun q : ↥(J.carrier ×ˢ χ.source) => ?_)).mpr h₄
    change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ q.val.2 : Space →L[ℝ] Space) (u q.val i) = _
    rw [mfderiv_eq_fderiv,hu q.val q.2.1 i]
    rfl

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Optical.Buffer.Preparation p} {F : Buffer.CapChoices} {S h η I₀ cs K : ℝ} {j : ℕ}

/-- Transport data and a record have the same product and phase on the closed slab, the same
volumes, and centre norms which are comparable with the factor `√K`. -/
structure SameProduct (G : Transport S K) (R : AngularCap P F S h η I₀ cs j) : Prop where
  phase : SamePhase G.phase R.phase
  slices : ∀ t, PhaseSlab.sliceVolume G.slab t = PhaseSlab.sliceVolume R.slab t
  volume : G.V = PhaseSlab.slabVolume R.slab
  centre : ∀ (θ : Sphere) (W : Type) [NormedAddCommGroup W] (H : ℝ × Space → W),
    (G.chart θ).R H ≤ ENNReal.ofReal √K * R.mixed θ 2 ⊤ H

namespace SameProduct

variable {G : Transport S K} {b : Cap G} {R : AngularCap P F S h η I₀ cs b.j}
    (hs : SameProduct G R)
include hs

theorem normal {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) : G.N q θ = R.N q θ :=
  congrArg Prod.snd (hs.phase.N hq θ)

/-- The increments `w = √Λ(N_ω - N_ν)` agree. -/
theorem increment {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) : b.w q θ = R.w b.ν q θ := by
  rw [Cap.w,b.dyadic,hs.normal hq,hs.normal hq]
  rfl

/-- A frame of the transport data with the components of the record. -/
theorem exists_frame : ∃ e : SliceFrame G.slab,
    ∀ q : Event, q.1 ∈ Icc 0 S → ∀ v, e.vector q v = R.components q v := by
  obtain ⟨e,he⟩ := exists_same_frame hs.phase.slab R.frame
  refine ⟨e,fun q hq v => congrArg (WithLp.toLp 2) (funext fun i => ?_)⟩
  rw [he q hq,hs.phase.slab.slice hq]

/-- **The caps as cap operators.** For a symbol with the values of a continuous function of the
angle, the signed cap at a point of the closed slab is the operator of the record at the class of
`η_ν h_a`. -/
theorem signed_eq {e : SliceFrame G.slab}
    (he : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ v, e.vector q v = R.components q v)
    (hc : SameCap (R.spectral b.ν) b.toDatum) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1)
    {f : (R.spectral b.ν).data}
    (hf : (R.spectral b.ν).Represents f (angularMul b.η (b.h a)))
    {U U' : Event → Sphere → ℝ} (hU : b.Symbol U)
    (hU' : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, U q θ = U' q θ) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (hC : Continuous (U' q)) (k : ℕ) :
    b.signed e a k U q = R.op b.ν (R.tensor b.ν k U') f q := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hC.continuousOn
  have h₀ : 0 ≤ M := (norm_nonneg _).trans (hM b.ν (mem_univ _))
  have h₁ := (CapInputs.Point.cap_eq (b.capData.operator e) (k := k) (x := q)
    ⟨hq,mem_univ _⟩ ha (hU.complex e) (M := M) (fun θ _ => by
      rw [Complex.norm_real,hU' q hq θ]
      exact hM θ (mem_univ θ)) h₀).1
  have h₂ : CapInputs.Point.amplitude (b.capData.operator e) k (fun q θ => (U q θ : ℂ)) q =
      fun θ => (b.η θ : ℂ) • R.tensor b.ν k U' q θ := funext fun θ => by
    refine congrArg ((b.η θ : ℂ) • ·) ?_
    refine congrArg₂ (TransportCap.power k) ?_ (congrArg Complex.ofReal (hU' q hq θ))
    exact (he q hq _).trans (congrArg (R.components q) (hs.increment hq θ))
  have h₃ : (b.capData.operator e).u q = fun θ => R.u (q.1,q.2,θ) :=
    funext fun θ => hs.phase.phase q.1 hq q.2 θ
  have h₄ : Continuous (R.tensor b.ν k U' q) := AngularCap.tensor_continuous hq b.ν k hC
  obtain ⟨M',hM'⟩ := R.tensor_bounded hq b.ν k hC
  have h₅ : Measurable fun θ => R.u (q.1,q.2,θ) :=
    h₃ ▸ CapInputs.Point.phase_borel (b.capData.operator e) (x := q) ⟨hq,mem_univ _⟩
  refine h₁.trans ?_
  rw [h₂,h₃]
  refine (synthesis_angular_weight _ _ _ _).symm.trans ?_
  exact (synthesis_cap (R.spectral b.ν) (hc.datum ha) h₅ h₄.stronglyMeasurable
    fun θ _ => hM' θ).trans (hf.operator_eq _ _).symm

/-- In every frame the cap has the length of the operator of the record. -/
theorem signed_length (hc : SameCap (R.spectral b.ν) b.toDatum) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1)
    {f : (R.spectral b.ν).data}
    (hf : (R.spectral b.ν).Represents f (angularMul b.η (b.h a)))
    {U U' : Event → Sphere → ℝ} (hU : b.Symbol U)
    (hU' : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, U q θ = U' q θ) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (hC : Continuous (U' q)) (k : ℕ) (e : SliceFrame G.slab) :
    ‖b.signed e a k U q‖ₑ = ‖R.op b.ν (R.tensor b.ν k U') f q‖ₑ := by
  obtain ⟨e',he⟩ := hs.exists_frame
  rw [← hs.signed_eq he hc ha hf hU hU' hq hC k,← ofReal_norm,← ofReal_norm,
    b.signed_norm e' e hq]

end SameProduct
end Curvature.Aggregation.PrefixData
