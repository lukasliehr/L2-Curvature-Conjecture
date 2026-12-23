import Curvature.Optical.MassiveShear.Estimates.Statement
import Curvature.Optical.MassiveShear.Prefix.Family

/-!
# Localized massive data on the prepared product

For Lemma `st:fd115-2:massive`. The conclusion fixes the comparison constant, the thresholds, the
exterior constant and the constant of the shear estimates before the slab, the sizes and the
prefix. The localization of a prefix has the slab, the phase, the frame, the charts and the cutoff
of the buffer and the graph charts of the sharp prefix, and its split realizes the localized shear
estimates of each record formed from this buffer. The estimates of the split are the ones of
`st:a19-shear-sector:comparison` in the norms of the localization.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open Angular (Sphere Space)
open Bootstrap.SharpEstimate (Conclusion)
open Buffer (AngularCap AngularChoices AngularPrefix CapChoices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The conclusion of `st:fd115-2:massive` with its constants, for the thresholds `h_s`, `η_s` of
the sharp estimate. -/
structure LocalizedMassive (P : AngularChoices p₀) (hs ηs : ℝ) {K : ℝ} (T : Thresholds K)
    (Cₑ hm ηm C : ℝ) : Prop where
  one_K : 1 ≤ K
  one_Cₑ : 1 ≤ Cₑ
  ray : 0 < hm
  data : 0 < ηm
  positive : 0 < C
  /-- Each prefix within the tests supplies the localized family on its own slab, and the same
  localization realizes the shear estimates of the records formed from its buffer. -/
  realize : ∀ {S h η : ℝ} (D : AngularPrefix P S h η), h ≤ min hs hm → η ≤ min ηs ηm →
    ∃ L : Localized T P.profiles P.step S h η P.par.Λ 2 P.I₀ (2*√2) P.R Cₑ,
      L.toGeometry = base D ∧ L.buffer = D.buffer.input ∧
      (∀ v θ, (L.face v θ).x = (branch D θ).face (-v)) ∧
      D.buffer.toBufferSlab.ShearBounds P.ι L.U η C L.Z ∧
      ∀ {F : CapChoices} {cs : ℝ} {j : ℕ} (R : AngularCap P.toPreparation F S h η P.I₀ cs j),
        R.toPreparedBuffer = D.buffer → R.toBufferSlab.ShearBounds P.ι L.U η C L.Z

/-- Definition `st:fd115-2:shear-estimates` for the records formed from the buffer of a prefix. -/
theorem LocalizedMassive.shearEstimates {P : AngularChoices p₀} {hs ηs K Cₑ hm ηm C : ℝ}
    {T : Thresholds K} (H : LocalizedMassive P hs ηs T Cₑ hm ηm C) {S h η : ℝ}
    (D : AngularPrefix P S h η) (hh : h ≤ min hs hm) (hη : η ≤ min ηs ηm) {F : CapChoices}
    {cs : ℝ} {j : ℕ} (R : AngularCap P.toPreparation F S h η P.I₀ cs j)
    (hR : R.toPreparedBuffer = D.buffer) : R.ShearEstimates C := by
  obtain ⟨L,-,-,-,-,hb⟩ := H.realize D hh hη
  exact ⟨H.positive,L.U,L.Z,hb R hR⟩

/-- The estimates of the split of a localized family, in the norms of the localization. -/
structure SplitBounds {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Buffer.Step}
    {S h η Λ A₀ I₀ C R Cₑ : ℝ} (L : Localized T prof φ S h η Λ A₀ I₀ C R Cₑ) (C₁ C₂ : ℝ) :
    Prop where
  inner : ∀ α, L.supremum (Icc 0 S) L.bounded + L.own (Icc 0 S) α 2 (fun p => L.bounded p α) +
    L.own (Icc 0 S) α 6 (fun p => L.bounded p α) ≤ ENNReal.ofReal (C₁*η)
  rest : ∀ α, L.own (Icc 0 S) α 2 (fun p => L.rest p α) +
    L.own (Icc 0 S) α 6 (fun p => L.rest p α) + L.bulk (Icc 0 S) 6 (fun p => L.rest p α) ≤
      ENNReal.ofReal (C₁*η)
  increment : ∀ q, q = 4 ∨ q = 6 → ∀ α σ, L.bulk (Icc 0 S) q (fun p => L.rest p α - L.rest p σ) ≤
    ENNReal.ofReal (C₂*η*‖(α : Space) - σ‖)

/-- The passage from the estimates of the split to the conclusion. The hypothesis H is the content
of `st:a19-shear-sector:comparison` for the parameters of the preparation. -/
theorem localizedMassive_of_split (P : AngularChoices p₀) {hs ηs B : ℝ}
    (Hs : Conclusion P.cutoff P.profiles P.Ks hs ηs B)
    (H : ∀ {K : ℝ} (T : Thresholds K) {Cₑ : ℝ}, 1 ≤ Cₑ → ∃ C₁ C₂ : ℝ, ∀ {S h η : ℝ}
      (L : Localized T P.profiles P.step S h η P.par.Λ 2 P.I₀ (2*√2) P.R Cₑ), SplitBounds L C₁ C₂) :
    ∃ (K Cₑ hm ηm C : ℝ) (T : Thresholds K), LocalizedMassive P hs ηs T Cₑ hm ηm C := by
  have k₁ := one_le_two.trans (faceConst_ge P Hs.bound.le).1
  obtain ⟨T⟩ := Thresholds.exists P.cutoff k₁
  obtain ⟨Cₑ,hC,hχ⟩ := hat_exterior P
  obtain ⟨C₁,C₂,H⟩ := H T hC
  have hT := half_pos T.pos
  refine ⟨faceConst P B,Cₑ,T.c/2,min 1 (T.c/2),max 1 (max C₁ C₂),T,k₁,hC,hT,lt_min one_pos hT,
    zero_lt_one.trans_le (le_max_left _ _),fun {S h η} D hh hη => ?_⟩
  have hc : h + η ≤ T.c := by
    have h₁ := hh.trans (min_le_right _ _)
    have h₂ := (hη.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  let L := localized D Hs (hh.trans (min_le_left _ _)) (hη.trans (min_le_left _ _)) T hc hC (hχ D)
  have hb : D.buffer.toBufferSlab.ShearBounds P.ι L.U η (max 1 (max C₁ C₂)) L.Z :=
    L.shearBounds ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (H L).inner (H L).rest (H L).increment
  refine ⟨L,rfl,rfl,fun _ _ => rfl,hb,fun {F cs j} R hR => ?_⟩
  have h₁ : R.toBufferSlab = D.buffer.toBufferSlab := congrArg (·.toBufferSlab) hR
  rw [h₁]
  exact hb

end Curvature.Optical.MassiveShear.Prefix
