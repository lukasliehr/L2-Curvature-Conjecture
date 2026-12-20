import Curvature.Sobolev.VectorDistribution.Real

/-!
# A common Hausdorff space of vector distributions

Lemma 4.28 (`st:fourier:vector-distributions`). The locally integrable
classes and the Sobolev classes take values in a single distribution
space for each scalar field. Their agreement set is closed at every
order. At nonnegative order it is precisely the graph of a.e. equality
of the physical representatives.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap

namespace Curvature.Sobolev.VectorDistribution

variable {d : ℕ} [NeZero d] {s : ℝ} {E : Type*} [NormedAddCommGroup E]

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem closed_complex_pairs (s : ℝ) :
    IsClosed {z : L1Loc d ℂ E × Hs s d E | L1Loc.injection z.1 = complexInjection s z.2} :=
  closed_agreement L1Loc.injection.continuous (complexInjection s).continuous

theorem complex_agreement (hs : 0 ≤ s) (u : L1Loc d ℂ E) (v : Hs s d E) :
    L1Loc.injection u = complexInjection s v ↔ u.repr =ᵐ[volume] Hs.physical hs v := by
  let h := (Lp.memLp (Hs.physical hs v)).locallyIntegrable (by norm_num)
  rw [complexInjection_physical hs, L1Loc.injection_injective.eq_iff]
  exact ⟨fun he ↦ he.symm ▸ L1Loc.repr_ofFunction ℂ h,
    fun he ↦ L1Loc.ext (he.trans (L1Loc.repr_ofFunction ℂ h).symm)⟩

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [NeZero d] in
theorem real_image (s : ℝ) :
    let i := (Hs.realSpace s d E).subtypeₗᵢ
    IsClosed (range i) ∧ DenseRange (Hs.ofRealSchwartz (d := d) (E := E) s) ∧
      ∀ v : Hs s d (Complexified E),
        v ∈ range i ↔ (fun ξ ↦ Complexified.conjugate E (v.frequency (-ξ))) =ᵐ[volume] v.frequency := by
  have he : range ⇑(Hs.realSpace s d E).subtypeₗᵢ = (Hs.realSpace s d E : Set _) :=
    Subtype.range_coe
  dsimp only
  rw [he]
  exact ⟨Hs.isClosed_realSpace,Hs.dense_ofRealSchwartz s,
    fun v ↦ Hs.mem_realSpace_iff_ae v EventuallyEq.rfl⟩

theorem closed_real_pairs (s : ℝ) :
    IsClosed {z : L1Loc d ℝ E × Hs.realSpace s d E |
      L1Loc.injection z.1 = realInjection s z.2} :=
  closed_agreement L1Loc.injection.continuous (realInjection s).continuous

theorem real_agreement (hs : 0 ≤ s) (u : L1Loc d ℝ E) (v : Hs.realSpace s d E) :
    L1Loc.injection u = realInjection s v ↔ u.repr =ᵐ[volume] Hs.realPhysical hs v := by
  let h := (Lp.memLp (Hs.realPhysical hs v)).locallyIntegrable (by norm_num)
  rw [realInjection_physical hs, L1Loc.injection_injective.eq_iff]
  exact ⟨fun he ↦ he.symm ▸ L1Loc.repr_ofFunction ℝ h,
    fun he ↦ L1Loc.ext (he.trans (L1Loc.repr_ofFunction ℝ h).symm)⟩

end Real
end Curvature.Sobolev.VectorDistribution
