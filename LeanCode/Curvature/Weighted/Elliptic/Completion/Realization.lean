import Curvature.Weighted.Elliptic.Completion.Approximation
import Curvature.Weighted.Elliptic.Completion.Piece
import Curvature.Weighted.Elliptic.Completion.Pullback

/-!
# Identification of the scalar energy completion

For Lemma 16.8, a single piece of the partition gives one element
of the energy completion. Sum these elements, identify the resulting
L⁶ function and recover the original weak differential by uniqueness.
This works for any test Sobolev bound on the given metric.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Green (covectorLength Covector WeakDifferential)
open Harmonic (volumeMeasure)
open Hilbert
open Hilbert.ManifoldEnergy (SobolevBound Space tests covector)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {S : ℝ} (A : AtlasData hg) (h : SobolevBound hg S) {u : M → ℝ} {q : Covector M}

theorem piece_mem (hu : MemLp u 6 A.μ) (hw : WeakDifferential hg univ u q)
    (hq : MemLp (covectorLength g q) 2 A.μ) (i : A.Index) :
    ∃ b : Space h, ⇑b.value =ᵐ[A.μ] fun p => A.ζ i p * u p := by
  obtain ⟨hz,hd,hw'⟩ := A.energy_piece hu hw hq i
  obtain ⟨v,hv,hk,ht,hl⟩ := A.approximate_piece i hz hd hw' (A.piece_off_both u q i)
  have hm : MemLp (A.ζ i) ⊤ A.μ := memLp_top_of_bound
    (A.smooth i).continuous.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (A.range i x).1]
      exact (A.range i x).2)
  refine Completion.supported_limit h (A.atlas i) (A.comparison i) (hu.smul hm)
    ?_ (fun _ hx => (A.scalarPiece_on i u hx).symm) hd hv hk ht hl
  intro p hp
  exact A.support_source i (subset_tsupport _ (fun he => hp (show A.ζ i p * u p = 0 by rw [he,zero_mul])))

theorem realize (hu : MemLp u 6 A.μ) (hw : WeakDifferential hg univ u q)
    (hq : MemLp (covectorLength g q) 2 A.μ) :
    ∃ b : Space h, ⇑b.value =ᵐ[A.μ] u ∧ (∀ᵐ p ∂A.μ, covector b p = q p) ∧
      ‖b‖ = (eLpNorm (covectorLength g q) 2 A.μ).toReal := by
  choose v hv using A.piece_mem h hu hw hq
  let b := ∑ i, v i
  have he : ⇑b.value =ᵐ[A.μ] u := by
    have hh : b.value = ∑ i, (v i).value := map_sum (EnergySpace.valueL _) v Finset.univ
    rw [hh]
    refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => (v i).value)).trans ?_
    filter_upwards [ae_all_iff.mpr hv] with p hp
    simp only [hp,← Finset.sum_mul,A.partition,one_mul]
  have hd : ∀ᵐ p ∂A.μ, covector b p = q p := by
    have h₀ := (Green.Energy.hasH1Loc_of_ae b he isOpen_univ).toWeakDifferential.unique hw
    rwa [Measure.restrict_univ] at h₀
  refine ⟨b,he,hd,?_⟩
  rw [Green.Energy.norm_eq]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hd.mono fun x hx => by
    simp [covectorLength,hx]))

theorem energy_iff (u : M → ℝ) :
    (∃ b : Space h, ⇑b.value =ᵐ[A.μ] u) ↔
      MemLp u 6 A.μ ∧ ∃ q, WeakDifferential hg univ u q ∧
        MemLp (covectorLength g q) 2 A.μ := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨(Lp.memLp b.value).ae_eq hb,_,(Green.Energy.hasH1Loc_of_ae b hb
      isOpen_univ).toWeakDifferential,Green.Energy.differential_mem b⟩
  · rintro ⟨hu,q,hw,hq⟩
    obtain ⟨b,hb,_⟩ := A.realize h hu hw hq
    exact ⟨b,hb⟩

end Curvature.Weighted.Elliptic.AtlasData
