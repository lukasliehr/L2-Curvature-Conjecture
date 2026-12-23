import Curvature.Aggregation.PrefixAngular.Main
import Curvature.Aggregation.PrefixDomain.Choices

/-!
# The sectors of the signed preparation domain

Lemma `st:fd147-3:domain`, field (1). The assembled input of the angular lemma belongs to the
product of the datum, to its pair `(u₋,u₊)`, to the cap `(O,g_in,qk_in)` and to the actual cap size.
So it is a datum of `st:angular:sectors` on both signed prefixes, at the broad size `C_bη`. The
records at the frequencies `2^j` restrict to the powers `{-3,…,3}` and to the diameter `d₀` of the
cells. One split of the shear serves the prefix and the increasing buffer of the datum.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixDomain

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.PhaseSlab (OpticalSlab)
open Optical.Buffer (AngularCap AssemblyInput BufferSlab CapChoices PreparedBuffer SameSlab)
open Optical.NormalData (Sign minus plus)
open PrefixAngular (angular_records assemblyBound_spec broadCost small_below small_both small_mono)
open PrefixData (FullChoices bufferSlab_transfer relist)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### Records and inputs on one buffer -/

/-- A record is determined by its prepared buffer. -/
theorem record_ext {P : Optical.Buffer.Preparation p} {F : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    {K K' : AngularCap P F S h η I₀ cs j} (h : K.toPreparedBuffer = K'.toPreparedBuffer) :
    K = K' := by
  obtain ⟨B,h₁,h₂,h₃⟩ := K
  obtain ⟨B',h₁',h₂',h₃'⟩ := K'
  obtain rfl : B = B' := h
  rfl

/-- Equal optical slabs have the same lapse and slice metrics. -/
theorem sameSlab_of_eq {S : ℝ} {Q Q' : OpticalSlab S Space} (h : Q = Q') :
    SameSlab Q.slab Q'.slab := by
  subst h
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- An assembly input at the actual cap size of a signed prefix, on its product and with its pair of
phases and its cap, is a datum of field (1) with every split `(U,W)`. -/
theorem exists_sectorDatum {C : OpticalChoices p} {S η h s : ℝ}
    (Z : SignedPrefix C.toPrefixChoices S η) (hs : Z.inputSize = s)
    (I : AssemblyInput C.assembly S h η s) (hc : I.buffer.cap = Z.signedCap)
    (h₁ : SameSlab I.buffer.slab Z.datum.slab)
    (h₂ : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
      I.buffer.u (t,x,θ) = Z.datum.u minus (t,x,θ) ∧
        I.buffer.plus (t,x,θ) = Z.datum.u plus (t,x,θ))
    (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (W : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) :
    ∃ E : SectorDatum C Z h, E.U = U ∧ E.Z = W ∧ E.input.buffer = I.buffer := by
  subst hs
  exact ⟨⟨I,hc,h₁,h₂,U,W⟩,rfl,rfl,rfl⟩

/-! ### Field (1) -/

/-- **Field (1) of the signed preparation domain.** For all sufficiently small data every signed
prefix of the datum has a datum of the angular and buffered estimates at `h = C_bη`, with the tests
of the prepared choices. Its split satisfies the shear bounds on the increasing buffer of the datum,
and the fields `X°,Y°` of the prefix and of this buffer agree. -/
theorem exists_sectors (G : FullChoices.{u} p)
    (hG : PrefixAngular.Fitted.{u} G.toIndividualChoices) (N : DomainNumbers G) :
    G.toDomainChoices.Small.{u} fun X D => ∀ (σ : Sign)
      (Z : SignedPrefix N.optical.toPrefixChoices X.S X.record.q.η),
      X.IsSigned D.labels.toLabelCharts G.comparisons.spec.1.2.2.2.2.1 G.cap.system σ Z →
        ∃ (h : ℝ) (E : SectorDatum N.optical.toOpticalChoices Z h),
          E.Estimates N.optical.tests ∧
          (D.uniform.buffer minus).ShearBounds G.χ₀ E.U X.record.q.η G.tests.shear E.Z ∧
          ∀ q θ, (D.uniform.buffer minus).innerShear G.χ₀ E.U q θ = E.inner q θ ∧
            (D.uniform.buffer minus).restShear G.χ₀ E.U q θ = E.rest q θ := by
  have hb : 0 < broadCost G.toDomainChoices :=
    zero_lt_one.trans_le (assemblyBound_spec.{u} G.toDomainChoices).1.1
  refine small_mono (small_both (FullChoices.small_of_individual (angular_records hG))
    (small_both (small_below G.toDomainChoices G.tests.η_pos)
      (small_below G.toDomainChoices (div_pos G.tests.h_pos hb))))
    fun X D hX σ Z hZ => ?_
  obtain ⟨⟨I,hI,-,H⟩,hη,hh⟩ := hX
  choose K hK hE hE' using H
  -- the split of the record at the frequency one
  obtain ⟨-,U,W,hs⟩ := (hE 0).shear
  have hι : G.assembly.toPreparation.ι = G.χ₀ := G.assembly_eq.2.1
  have hs₁ : I.buffer.ShearBounds G.χ₀ U X.record.q.η G.tests.shear W := by
    rw [← hι,← hK 0]
    exact hs
  -- the objects of the prefix
  have h₁ : Z.signedCap = X.record.datum.input := by
    rw [SignedPrefix.signedCap,hZ.cap,hZ.sign]
  have h₂ : Z.inputSize = X.record.capSize := by
    refine Z.inputSize_spec.2.2.2.symm.trans ?_
    rw [SignedPrefix.signedCap,hZ.cap]
    exact X.numbers.2.2.2.2.2.1.2.2 Z.q
  have h₃ : SameSlab I.buffer.slab Z.datum.slab := by
    rw [hZ.datum]
    exact sameSlab_of_eq hI.slab
  obtain ⟨E,rfl,rfl,hB⟩ := exists_sectorDatum (C := N.optical.toOpticalChoices) Z h₂ I
    (hI.cap.trans h₁.symm) h₃
    (fun t _ x θ => by
      rw [hZ.datum]
      exact ⟨hI.increasing (t,x,θ),congrFun hI.partner (t,x,θ)⟩) U W
  refine ⟨_,E,?_,?_,fun q θ => ⟨?_,?_⟩⟩
  · refine SectorDatum.Estimates.withAperture (T := G.restricted) ?_ _ (le_min G.aperture_small.1
      G.aperture_small.2)
    refine E.estimates_of_angular ⟨G.cap.diameter,G.aperture_small.1⟩ ?_ hη ?_ fun j => ?_
    · exact (le_div_iff₀' hb).mp hh
    · rw [hB]
      exact hs₁
    · have h₄ := (hE j).restrict (F' := N.optical.toOpticalChoices.capChoices G.restricted)
        (V := lapseList) rfl (G.powers_eq ▸ Finset.subset_union_left) G.restricted.zero_mem
        G.restricted.neg_one_mem rfl
      have h₅ : E.record G.restricted j = relist _ (K j) := record_ext (hB.trans (hK j).symm)
      rw [h₅]
      exact h₄
  · exact bufferSlab_transfer (P := fun B => B.ShearBounds G.χ₀ E.U X.record.q.η G.tests.shear E.Z)
      G.toIndividualChoices.ratio_eq hI.slab hs₁
  · rw [SectorDatum.inner,hB]
    exact bufferSlab_transfer (P := fun B => B.innerShear G.χ₀ E.U q θ =
      I.buffer.innerShear G.χ₀ E.U q θ) G.toIndividualChoices.ratio_eq hI.slab rfl
  · rw [SectorDatum.rest,hB]
    exact bufferSlab_transfer (P := fun B => B.restShear G.χ₀ E.U q θ =
      I.buffer.restShear G.χ₀ E.U q θ) G.toIndividualChoices.ratio_eq hI.slab rfl

end Curvature.Aggregation.PrefixDomain
