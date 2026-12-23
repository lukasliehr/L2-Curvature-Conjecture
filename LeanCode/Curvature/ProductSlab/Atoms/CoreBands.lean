import Curvature.ProductSlab.Atoms.Annular
import Curvature.ProductSlab.Atoms.Budget
import Curvature.Strichartz.Parametrix.Operators

/-!
# Core atoms as finite sums of bands

First step of Proposition `st:improve2B:fixed:atoms`. The amplitude `f_σ = λ⁻¹h_σ` of a smooth pair
has its radial support in some `[r₁,r₂]` with `0 < r₁`, so only finitely many dyadic bands meet it,
and the partition sums to one there. Hence `Ph` is a finite sum of bands on the slab. The weighted
amplitude `λ²f_σ` is `λh_σ`.
-/

open Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Impulse (SmoothPair component)
open Restart.Completed.Annular (annular_moment integrand)
open Strichartz (Annular)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- An annular amplitude is the sum of finitely many of its bands. -/
theorem Partition.finite_sum (ψ : Partition) {f : Space → ℂ} (hf : Annular f) :
    ∃ E : Finset ℤ, f =ᵐ[volume] fun ξ => ∑ p ∈ E, ψ.piece f p ξ := by
  obtain ⟨r₁,r₂,h₁,-,hA⟩ := hf.support
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max r₂ r₁⁻¹) (one_lt_two (α := ℝ))
  refine ⟨Finset.Icc (-(n:ℤ)) n,?_⟩
  filter_upwards [hA] with ξ hξ
  by_cases h : r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂
  · refine (ψ.piece_sum (norm_pos_iff.mp (h₁.trans_le h.1))).unique
      (hasSum_sum_of_ne_finset_zero fun p hp => ψ.piece_zero fun hs => hp ?_)
    have a₁ : (2:ℝ) ^ (p-1) < 2 ^ (n:ℤ) := by
      rw [zpow_natCast]
      exact hs.1.trans_lt (h.2.trans_lt ((le_max_left _ _).trans_lt hn))
    have a₂ : (2:ℝ) ^ (-(n:ℤ)) < 2 ^ (p+1) := by
      rw [zpow_neg,zpow_natCast]
      exact (inv_lt_of_inv_lt₀ h₁ ((le_max_right _ _).trans_lt hn)).trans_le (h.1.trans hs.2)
    rw [zpow_lt_zpow_iff_right₀ one_lt_two] at a₁ a₂
    rw [Finset.mem_Icc]
    omega
  · rw [hξ h]
    exact (Finset.sum_eq_zero fun p _ => by rw [Partition.piece,hξ h,mul_zero]).symm

/-- The bands of an amplitude with `λ²f ∈ L²` are integrable. -/
theorem Partition.piece_integrable (ψ : Partition) {f : Space → ℂ}
    (h : MemLp (weighted f) 2 volume) (p : ℤ) : Integrable (ψ.piece f p) volume := by
  obtain ⟨r₁,r₂,-,-,hA⟩ := (ψ.annular (p := p) h).support
  simpa only [pow_zero,one_smul] using annular_moment (ψ.annular (p := p) h).memLp hA 0

/-- The amplitude `f_σ = λ⁻¹h_σ`, zero at the origin. -/
def amplitude (f : Space → ℂ × ℂ) (ε : Sign) (ξ : Space) : ℂ := (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε

theorem weighted_amplitude (f : Space → ℂ × ℂ) (ε : Sign) (ξ : Space) :
    weighted (amplitude f ε) ξ = (‖ξ‖:ℂ) * component (f ξ) ε := by
  rw [weighted,amplitude,Complex.ofReal_pow,sq,mul_assoc]
  by_cases h : (‖ξ‖:ℂ) = 0
  · rw [h,zero_mul,zero_mul]
  · rw [mul_inv_cancel_left₀ h]

namespace Product

variable {S : ℝ} (P : Product S)

/-- At a point of the slab the phase is continuous in the direction. -/
theorem phase_continuous (σ : Sign) {p : Point 3} (hp : p ∈ strip 0 S) :
    Continuous fun θ => P.u σ θ p := by
  rcases P.nonneg.eq_or_lt with h | h
  · have hs := (Coarea.scalar_contMDiff ((P.smooth_u σ).2 h.symm)).continuous
    have hp' : p = ((0:ℝ),p.2) := Prod.ext (le_antisymm (hp.1.2.trans h.ge) hp.1.1) rfl
    rw [hp']
    exact hs.comp (Continuous.prodMk_right p.2)
  · have hs := (Coarea.scalar_contMDiff ((P.smooth_u σ).1 h)).continuous
    exact hs.comp (Continuous.prodMk_right
      (((⟨p.1,hp.1⟩ : Time.Domain.closedInterval h),p.2) : Time.Domain.closedInterval h × Space))

/-- The annular integrals are additive in the amplitude. -/
theorem wave_finset {α : Type*} (σ : Sign) (E : Finset α) {f : α → Space → ℂ}
    (hf : ∀ a ∈ E, Integrable (f a) volume) {p : Point 3} (hp : p ∈ strip 0 S) :
    P.wave σ (fun ξ => ∑ a ∈ E, f a ξ) p = ∑ a ∈ E, P.wave σ (f a) p := by
  refine Eq.trans (integral_congr_ae (.of_forall fun ξ => ?_)) (integral_finsetSum E fun a ha => ?_)
  · change (if ξ = 0 then 0 else _ * ∑ a ∈ E, f a ξ) = ∑ a ∈ E, if ξ = 0 then 0 else _ * f a ξ
    split_ifs
    · rw [Finset.sum_const_zero]
    · exact Finset.mul_sum _ _ _
  · have h := Strichartz.integrand_integrable (x := p) (a := fun _ : Point 3 × Sphere => 1)
      (u := fun q : Point 3 × Sphere => P.u σ q.2 q.1) (P.phase_continuous σ hp) continuous_const
      (hf a ha)
    refine h.congr (.of_forall fun ξ => ?_)
    simp only [integrand,mul_one]

variable {f : Space → ℂ × ℂ} (hf : SmoothPair f) (ψ : Partition) (R : Convention)
include hf

/-- On the slab the atom of a smooth pair is a finite sum of bands over both signs. -/
theorem atom_bands (hw : ∀ ε, MemLp (weighted (amplitude f ε)) 2 volume) :
    ∃ E : Sign → Finset ℤ, ∀ p ∈ strip 0 S, P.atom R f p =
      ∑ a ∈ Finset.univ.sigma E, P.band ψ R a.1 (amplitude f a.1) a.2 p := by
  have h (ε : Sign) : ∃ E : Finset ℤ, amplitude f ε =ᵐ[volume]
      fun ξ => ∑ q ∈ E, ψ.piece (amplitude f ε) q ξ := ψ.finite_sum (hf.annular ε)
  choose E hE using h
  refine ⟨E,fun p hp => ?_⟩
  change R.map (∑ ε, P.wave ε (amplitude f ε) p) = _
  rw [Finset.sum_sigma,map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [P.wave_congr ε (hE ε),P.wave_finset ε (E ε) (fun q _ => ψ.piece_integrable (hw ε) q) hp,
    map_sum]
  rfl

end Product

namespace AtomData

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X)

/-- The weighted amplitudes of a core pair are square integrable, and their norms are the two terms
of the cost `b(h)`. -/
theorem amplitude_norm {h : X} {f : Space → ℂ × ℂ} (he : D.spectral h =ᵐ[volume] f) (ε : Sign) :
    MemLp (weighted (amplitude f ε)) 2 volume ∧
      eLpNorm (weighted (amplitude f ε)) 2 volume =
        eLpNorm (radial (D.spectral h) ε) 2 volume := by
  have hw : radial (D.spectral h) ε =ᵐ[volume] weighted (amplitude f ε) := by
    filter_upwards [he] with ξ hξ
    rw [weighted_amplitude,radial,hξ]
  have hn := (eLpNorm_congr_ae (p := 2) hw).symm
  exact ⟨⟨(radial_measurable _ ε).aestronglyMeasurable.congr hw,hn.trans_lt (D.radial_lt h ε)⟩,hn⟩

theorem ofReal_budget (h : X) :
    ENNReal.ofReal (D.budget h) = ∑ ε, eLpNorm (radial (D.spectral h) ε) 2 volume := by
  rw [budget_apply,ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  exact Finset.sum_congr rfl fun ε _ => ENNReal.ofReal_toReal (D.radial_lt h ε).ne

end AtomData

end Curvature.ProductSlab.FixedPhase
