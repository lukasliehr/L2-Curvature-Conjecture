import Curvature.Analysis.Lorentz.Two.Distribution

/-!
# Sharp dyadic bounds for the second Lorentz index

Part 3, Lemma 11.24 (st:cz-a:lorentz-two). On each half-open
dyadic interval freeze the distribution at each endpoint. Countable
additivity and a bijective translation of the integer index give
the factors 3p/8 and 3p/2 even for infinite sums.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Lorentz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {E : Type*} [NNNorm E] (μ : Measure X) (f : X → E) {p : ℝ}

def dyadicTerm (p : ℝ) (j : ℤ) :=
  ENNReal.ofReal ((2:ℝ)^j) ^ 2 * distribution μ f ((2:ℝ)^j) ^ (2/p)

def dyadic (p : ℝ) := ∑' j : ℤ, dyadicTerm μ f p j

def band (j : ℤ) := Ico ((2:ℝ)^j) ((2:ℝ)^(j+1))

theorem band_disjoint : Pairwise (Function.onFun Disjoint band) := by
  have hd (i j : ℤ) (hij : i < j) : Disjoint (band i) (band j) := by
    refine disjoint_left.mpr fun x hi hj => ?_
    have h : (2:ℝ) ^ (i+1) ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hi.2.not_ge (h.trans hj.1)
  intro i j hij
  rcases hij.lt_or_gt with h|h
  · exact hd i j h
  · exact (hd j i h).symm

theorem band_union : ⋃ j : ℤ, band j = Ioi (0:ℝ) := by
  ext t
  rw [mem_iUnion,mem_Ioi]
  refine ⟨?_,fun ht => exists_mem_Ico_zpow ht (by norm_num : (1:ℝ) < 2)⟩
  rintro ⟨j,hj⟩
  exact (by positivity : 0 < (2:ℝ)^j).trans_le hj.1

theorem band_integral (j : ℤ) :
    (∫⁻ a in band j, ENNReal.ofReal a) = ENNReal.ofReal (3/2) * ENNReal.ofReal ((2:ℝ)^j)^2 := by
  let d := (2:ℝ)^j
  have hd : 0 < d := by unfold d; positivity
  have h : d ≤ d * 2 := by linarith
  have hi : IntegrableOn (fun a : ℝ => a) (Ioc d (d*2)) :=
    (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc d (d*2))] (fun a : ℝ => a) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ha => hd.le.trans ha.1.le
  rw [band,zpow_add₀ (by norm_num),zpow_one,← restrict_Ioo_eq_restrict_Ico,
    restrict_Ioo_eq_restrict_Ioc,← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le h,integral_id,← ENNReal.ofReal_pow hd.le,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/2)]
  congr 1
  unfold d
  ring

theorem dyadic_next (p : ℝ) (j : ℤ) :
    dyadicTerm μ f p (j+1) = 4 * (ENNReal.ofReal ((2:ℝ)^j)^2 *
      distribution μ f ((2:ℝ)^(j+1)) ^ (2/p)) := by
  have h : ENNReal.ofReal ((2:ℝ)^(j+1)) ^ 2 = 4 * ENNReal.ofReal ((2:ℝ)^j) ^ 2 := by
    rw [zpow_add₀ (by norm_num),zpow_one,mul_comm,ENNReal.ofReal_mul (by norm_num),mul_pow]
    norm_num
  rw [dyadicTerm,h,mul_assoc]

theorem dyadic_shift (p : ℝ) :
    dyadic μ f p = 4 * ∑' j : ℤ, ENNReal.ofReal ((2:ℝ)^j)^2 *
      distribution μ f ((2:ℝ)^(j+1)) ^ (2/p) := by
  rw [dyadic,← (Equiv.addRight (1:ℤ)).tsum_eq,← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => dyadic_next μ f p j

theorem band_bounds (hp : 0 < p) (j : ℤ) :
    let I := ∫⁻ a in band j, ENNReal.ofReal a * distribution μ f a ^ (2/p)
    ENNReal.ofReal (3/8) * dyadicTerm μ f p (j+1) ≤ I ∧
      I ≤ ENNReal.ofReal (3/2) * dyadicTerm μ f p j := by
  intro I
  have hm := antitone_distribution μ f
  have hq : 0 ≤ 2/p := by positivity
  have h₁ : (∫⁻ a in band j, ENNReal.ofReal a * distribution μ f ((2:ℝ)^(j+1)) ^ (2/p)) ≤ I :=
    setLIntegral_mono' measurableSet_Ico fun _ ha =>
      mul_le_mul_right (ENNReal.rpow_le_rpow (hm ha.2.le) hq) _
  have h₂ : I ≤ ∫⁻ a in band j, ENNReal.ofReal a * distribution μ f ((2:ℝ)^j) ^ (2/p) :=
    setLIntegral_mono' measurableSet_Ico fun _ ha =>
      mul_le_mul_right (ENNReal.rpow_le_rpow (hm ha.1) hq) _
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal,band_integral,mul_assoc] at h₁ h₂
  have he : ENNReal.ofReal (3/8) * 4 = ENNReal.ofReal (3/2) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/8)]
    norm_num
  rw [dyadic_next,← mul_assoc,he]
  exact ⟨h₁,h₂⟩

theorem dyadic_bounds (hp : 0 < p) :
    ENNReal.ofReal (3*p/8) * dyadic μ f p ≤ two μ f p ^ 2 ∧
    two μ f p ^ 2 ≤ ENNReal.ofReal (3*p/2) * dyadic μ f p := by
  have hs (c : ℝ) : ENNReal.ofReal (3*p/c) = ENNReal.ofReal p * ENNReal.ofReal (3/c) := by
    rw [← ENNReal.ofReal_mul hp.le]
    congr 1
    ring
  have hm (j : ℤ) : MeasurableSet (band j) := measurableSet_Ico
  rw [two_sq_distribution μ f hp,← band_union,lintegral_iUnion hm band_disjoint,
    hs,hs,mul_assoc,mul_assoc]
  constructor
  · apply mul_le_mul_right
    rw [dyadic,← (Equiv.addRight (1:ℤ)).tsum_eq (dyadicTerm μ f p),← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => (band_bounds μ f hp i).1
  · apply mul_le_mul_right
    rw [dyadic,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => (band_bounds μ f hp i).2

end Curvature.Lorentz
