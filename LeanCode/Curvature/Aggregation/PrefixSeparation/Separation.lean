import Curvature.Aggregation.CapTransfer.SeparatedPair
import Curvature.Aggregation.PrefixData.Angular.FirstOrder
import Curvature.Aggregation.PrefixSeparation.Notation

/-!
# Separation and the common spatial frame

Lemma `st:fd147-3:separation`. On all sufficiently small prefixes the chords of the normals at two
angles of the union of the closed caps of an ordered pair, including the centres, are comparable
with the distance of the angles, with the constant `K` of the parameters. The two angles have a
distance of at most `d₀+4δ`, so `K(d₀+4c_*) ≤ 1` gives `|N_α-N_α'| ≤ 1` and `g_t(N_α,N_α') ≥ 1/2`.
The process of Gram and Schmidt for the ordered coordinate vectors of the normal labels gives an
orthonormal frame of the slices which is smooth up to both time faces and does not depend on the
angle. The normals have jointly Borel components in this frame, and the degree-four margin holds on
the full closed caps with the chord constant `K` and the number `A` of the parameters.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Angular.Assembled (SeparatedCaps)
open CapTransfer (SlabPoint)
open Initial.Annulus (Parameters)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open Slab (side)
open Strategy.Provisional
open TransportCap (SliceFrame)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The common spatial frame. It is the one of the Gram–Schmidt formulas for the ordered coordinate
vectors, orthonormal and smooth up to both time faces, and it does not depend on the angle. The
normals `N_ω` have jointly Borel components on the closed slab times the sphere. -/
theorem spatial_frame :
    (∀ q : Event, q.1 ∈ Icc 0 S → ∀ i, X.frame.basis q i =
      TransportCap.Ortho.triple (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (X.datum.slab.slice q)
        i ∧ ∀ l, X.datum.slab.slice q (X.frame.basis q i) (X.frame.basis q l) =
          if i = l then 1 else 0) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun q => X.frame.basis q i) (side (Icc 0 S) Space)) ∧
    ∀ i, Measurable fun z : SlabPoint S × Sphere =>
      (X.frame.basis z.1.1).equivFun (X.N z.1.1 z.2) i :=
  ⟨fun q hq i => ⟨(X.frame_spec i).1 q hq,fun l => X.frame.ortho q hq i l⟩,
    fun i => (X.frame_spec i).2,CapTransfer.normal_measurable (G := X.charted) X.frame⟩

/-- Two angles in the union of the closed caps of two centres of `Γ(Ω)` have a distance of at most
`d₀+4δ`. -/
theorem cap_distance {j : ℕ} {k : Fin C.caps.K₀} {ν ν' : Sphere}
    (hν : ν ∈ (X.system j).centres ((X.system j).Ω k))
    (hν' : ν' ∈ (X.system j).centres ((X.system j).Ω k)) {α α' : Sphere}
    (hα : α ∈ (X.system j).B ν ∪ (X.system j).B ν')
    (hα' : α' ∈ (X.system j).B ν ∪ (X.system j).B ν') :
    ‖(α : Space) - α'‖ ≤ C.caps.d₀ + 4 * C.caps.δ j := by
  have h {β : Sphere} (hβ : β ∈ (X.system j).B ν ∪ (X.system j).B ν') :
      ∃ θ ∈ (X.system j).Ω k, ‖(β : Space) - θ‖ ≤ 2 * C.caps.δ j := by
    have h₁ {μ : Sphere} (hμ : μ ∈ (X.system j).centres ((X.system j).Ω k))
        (hβ : β ∈ (X.system j).B μ) : ∃ θ ∈ (X.system j).Ω k, ‖(β : Space) - θ‖ ≤
          2 * C.caps.δ j := by
      obtain ⟨-,θ,hθ,hΩ⟩ := (X.system j).mem_centres.mp hμ
      refine ⟨θ,hΩ,?_⟩
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (β : Space) μ θ
      have h₃ := (X.system j).mem_B.mp hβ
      have h₄ := (X.system j).mem_B.mp hθ
      rw [norm_sub_rev] at h₄
      linarith
    rcases hβ with hβ | hβ
    · exact h₁ hν hβ
    · exact h₁ hν' hβ
  obtain ⟨θ,hθ,h₁⟩ := h hα
  obtain ⟨θ',hθ',h₂⟩ := h hα'
  have h₃ := ((X.system j).macrocaps θ).2 k θ hθ θ' hθ'
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (α : Space) θ α'
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (θ : Space) θ' α'
  rw [norm_sub_rev] at h₂
  linarith

end SignedPrefix

/-- The separation of an ordered pair with the comparison `K` and the base `A`. All bounds hold on
the union of the two closed caps, which contains the centres. The last claim concerns the full
closed caps and every orthonormal frame of the slices, in particular the common spatial frame. It
contains the degree-four margin `6(2max(1,A,K))c_*/r_* ≤ (100K³)⁻¹`. -/
structure PairChoice.Separation {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    (o : PairChoice X) (K A : ℝ) : Prop where
  distance : ∀ α ∈ o.union, ∀ α' ∈ o.union,
    ‖(α : Space) - α'‖ ≤ C.caps.d₀ + 4 * C.caps.δ o.j ∧ K * ‖(α : Space) - α'‖ ≤ 1
  chord : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ α ∈ o.union, ∀ α' ∈ o.union,
    K⁻¹ * ‖(α : Space) - α'‖ ≤ X.datum.slab.length q (X.N q α - X.N q α') ∧
      X.datum.slab.length q (X.N q α - X.N q α') ≤ K * ‖(α : Space) - α'‖ ∧
      1/2 ≤ X.datum.slab.slice q (X.N q α) (X.N q α')
  caps : ∀ m, (o.cap m).Chord K
  margin : ∀ e : SliceFrame X.datum.slab, SeparatedCaps (X := SlabPoint S) (T := fun _ => Space)
    (fun x u v => X.datum.slab.slice x.1 u v) (fun x => e.basis x.1) (fun θ x => X.N x.1 θ)
    o.Λ A K C.caps.r C.caps.c (o.ν 0) (o.ν 1) (o.B 0) (o.B 1)

/-- The separation follows from the chord comparison on the sphere and the tests of the
parameters. -/
theorem PairChoice.separation {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    (o : PairChoice X) {K A : ℝ} (hK : 1 ≤ K) (hA : 0 < A)
    (hm : 6 * (2 * max 1 (max A K)) * C.caps.c / C.caps.r ≤ (100 * K ^ 3)⁻¹)
    (hd : K * (C.caps.d₀ + 4 * C.caps.c) ≤ 1)
    (hc : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ α α' : Sphere,
      K⁻¹ * ‖(α : Space) - α'‖ ≤ X.datum.slab.length q (X.N q α - X.N q α') ∧
        X.datum.slab.length q (X.N q α - X.N q α') ≤ K * ‖(α : Space) - α'‖) :
    o.Separation K A := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₁ : ∀ α ∈ o.union, ∀ α' ∈ o.union,
      ‖(α : Space) - α'‖ ≤ C.caps.d₀ + 4 * C.caps.δ o.j ∧ K * ‖(α : Space) - α'‖ ≤ 1 := by
    intro α hα α' hα'
    have h : ‖(α : Space) - α'‖ ≤ C.caps.d₀ + 4 * C.caps.δ o.j :=
      X.cap_distance (o.cap 0).mem (o.cap 1).mem hα hα'
    have h₂ := (o.radius 0).2.2.1
    exact ⟨h,le_trans (mul_le_mul_of_nonneg_left (h.trans (by linarith)) hK₀) hd⟩
  have h₂ : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ α ∈ o.union, ∀ α' ∈ o.union,
      1/2 ≤ X.datum.slab.slice q (X.N q α) (X.N q α') := by
    intro q hq α hα α' hα'
    have h : X.datum.slab.slice q (X.N q α) (X.N q α') =
        1 - X.datum.slab.length q (X.N q α - X.N q α') ^ 2 / 2 := (X.charted.s_eq hq α α').1
    have h₃ := (hc q hq α α').2.trans (h₁ α hα α' hα').2
    have h₄ : 0 ≤ X.datum.slab.length q (X.N q α - X.N q α') := Real.sqrt_nonneg _
    have h₅ : X.datum.slab.length q (X.N q α - X.N q α') ^ 2 ≤ 1 := pow_le_one₀ h₄ h₃
    linarith
  have hu {α : Sphere} (h : α ∈ o.B 0 ∪ o.B 1 ∪ {o.ν 0,o.ν 1}) : α ∈ o.union := by
    rcases h with h | rfl | rfl
    exacts [h,o.centre_union 0,o.centre_union 1]
  refine ⟨h₁,fun q hq α hα α' hα' => ⟨(hc q hq α α').1,(hc q hq α α').2,h₂ q hq α hα α' hα'⟩,
    fun m q hq θ _ => (hc q hq θ (o.ν m)).2,fun e => ?_⟩
  have hv (θ : Sphere) (i : Fin 3) :
      Measurable fun x : SlabPoint S => (e.basis x.1).equivFun (X.N x.1 θ) i :=
    (CapTransfer.normal_measurable (G := X.charted) e i).comp
      (measurable_id.prodMk measurable_const)
  have hb (m : Fin 2) {θ : Sphere} (h : θ ∈ o.B m) :
      ‖(θ : Space) - o.ν m‖ ≤ C.caps.c / √o.Λ := (o.mem_B.mp h).trans_eq (o.radius m).1
  exact {
    orthonormal := fun x => CapTransfer.frame_product (G := X.charted) e x.2
    borel := hv _
    borel' := hv _
    unit := fun x α _ => PhaseSlab.normal_unit X.phase x.2 (mem_univ α)
    frequency := o.Λ_ge
    weight := hA
    chord := hK
    separation := C.caps.one_le_r
    width := C.caps.c_mem.1
    margin := hm
    distance := o.separated.2
    cap := fun _ => hb 0
    cap' := fun _ => hb 1
    chords := fun x α _ β _ => hc x.1 x.2 α β
    sign := fun x α hα β hβ => le_trans (by norm_num) (h₂ x.1 x.2 α (hu hα) β (hu hβ)) }

namespace PrefixData

/-- The chord comparison of `u_-` on the whole sphere holds for the normals of every signed prefix
formed from the product. -/
theorem Base.IsSigned.chord {C : BaseChoices p} {μ : NormalRecord.Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C μ ε} {Λ : ℝ} {h : UniformDatum X.T Λ} {L : LabelCharts h}
    {K : ℝ} {hK : 1 ≤ K} {κ : CapConstants} {s : ∀ j, CapSystem κ j} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η} (hZ : X.IsSigned L hK s σ Z)
    {q : Event} (hq : q.1 ∈ Icc 0 X.S) (α α' : Sphere) :
    Z.datum.slab.length q (Z.N q α - Z.N q α') =
      X.T.slab.length q (PhaseSlab.normal X.phase q α - PhaseSlab.normal X.phase q α') := by
  refine (hZ.same.slab.length hq _).trans ?_
  exact congrArg₂ (fun u v => X.T.slab.length q (u - v)) (hZ.normal_eq hq α) (hZ.normal_eq hq α')

/-- **Lemma** `st:fd147-3:separation`. For all sufficiently small prefixes of the parameters every
increasing branch gives a signed prefix, and on every signed prefix every ordered pair satisfies
both chord bounds with `K` and `g_t(N_α,N_α') ≥ 1/2` on the union of the closed caps, including the
centres, and the degree-four margin with the numbers `K` and `A` of the parameters on the full
caps. The common spatial frame is the one of the Gram–Schmidt formulas. -/
theorem prefix_separation (C : FullChoices.{u} p) : C.toDomainChoices.Small.{u} fun X D =>
    ∀ σ : Sign, (∃ Z : SignedPrefix C.choices.signed X.S X.record.q.η,
        X.IsSigned D.labels.toLabelCharts C.comparisons.spec.1.2.2.2.2.1 C.cap.system σ Z) ∧
      ∀ Z : SignedPrefix C.choices.signed X.S X.record.q.η,
        X.IsSigned D.labels.toLabelCharts C.comparisons.spec.1.2.2.2.2.1 C.cap.system σ Z →
          (∀ s : CapChoice Z, s.Chord C.comparisons.K) ∧
          (∀ o : PairChoice Z, o.Separation C.comparisons.K C.comparisons.A) ∧
          (∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ i, Z.frame.basis q i =
            TransportCap.Ortho.triple (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
              (Z.datum.slab.slice q) i ∧
            ∀ l, Z.datum.slab.slice q (Z.frame.basis q i) (Z.frame.basis q l) =
              if i = l then 1 else 0) ∧
          (∀ i, ContDiffOn ℝ ∞ (fun q => Z.frame.basis q i) (side (Icc 0 X.S) Space)) ∧
          ∀ i, Measurable fun z : SlabPoint X.S × Sphere =>
            (Z.frame.basis z.1.1).equivFun (Z.N z.1.1 z.2) i := by
  have hK := C.comparisons.spec.1.2.2.2.2.1
  have hA : 0 < C.comparisons.A := zero_lt_one.trans_le (hK.trans C.margins.base)
  obtain ⟨η₀,h₀,H⟩ := C.individual
  refine ⟨η₀,h₀,fun X D hX σ => ⟨?_,fun Z hZ => ?_⟩⟩
  · obtain ⟨Z,hZ,-⟩ := (H X D hX).signed σ
    exact ⟨Z,hZ⟩
  · have hc : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ α α' : Sphere,
        C.comparisons.K⁻¹ * ‖(α : Space) - α'‖ ≤ Z.datum.slab.length q (Z.N q α - Z.N q α') ∧
          Z.datum.slab.length q (Z.N q α - Z.N q α') ≤ C.comparisons.K * ‖(α : Space) - α'‖ := by
      intro q hq α α'
      have h₁ := hZ.chord hq α α'
      have h₂ := (H X D hX).chord q hq α α'
      exact ⟨h₂.1.trans_eq h₁.symm,h₁.trans_le h₂.2⟩
    exact ⟨fun s q hq θ _ => (hc q hq θ s.ν).2,
      fun o => o.separation hK hA C.margin C.diameter hc,Z.spatial_frame⟩

end PrefixData
end Curvature.Aggregation
