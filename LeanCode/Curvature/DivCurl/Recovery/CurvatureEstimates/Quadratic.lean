import Curvature.DivCurl.Recovery.CurvatureEstimates.Products
import Curvature.DivCurl.Recovery.Commute.Gauss
import Curvature.DivCurl.Recovery.Restrict.Estimates.Convolution

/-!
# The two factors of the second form in Gauss

For `st:a21-intrinsic-recovery:bounds`, both factors are controlled
in fourth norm unless all n+1 derivatives fall on a single factor.
Only in this last case do we use the pointwise bound on k. At the
first step, estimate the product of curvature with k directly.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Recovery.Commute Recovery.Estimates
open Harmonic (X)

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace K Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)

local notation "ℛ" => length (M := M) h.spatial (curvature_regular h.spatial)

def kPair (t : ℕ) (x : M) : ℝ :=
  convolution (fun i => h.kJetLength i x) (fun j => h.kJetLength j x) t

theorem kPair_zero : h.kPair 0 = h.kJetLength 0 * h.kJetLength 0 := by
  funext x
  simp [kPair,Recovery.Commute.convolution]

theorem gauss_dominated (t : ℕ) (x : M) :
    ℛ t x ≤ 3 ^ (4+t) * (h.uJet 0 t x + 2 * 2^t * h.kPair t x) := by
  rw [mul_assoc (2:ℝ)]
  exact (gauss_bound h t x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.U_length_le_uJet 0 t ∅ x) le_rfl) (by positivity))

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {n : ℕ} {L : ℝ}

local notation "μ₀" => h.spatial.spatialVolume b₀

theorem measurable_curvature_length (t : ℕ) :
    Measurable (α := h.spatial.spatialSpace b₀) (ℛ t) :=
  h.spatial.spatialVolume_measurable b₀
    (h.spatial.continuous_tensorNorm_regular
      (h.spatial.covJets_regular (curvature_regular h.spatial).coarea t)).measurable

theorem measurable_kPair (t : ℕ) :
    Measurable (α := h.spatial.spatialSpace b₀) (h.kPair t) :=
  convolution_measurable (A := h.spatial.spatialSpace b₀) h.kJetLength h.kJetLength
    h.measurable_kJetLength h.measurable_kJetLength t

theorem kPair_two (hk : h.JetControl n L) (h₀ : ∀ p, h.kJetLength 0 p ≤ L)
    (t : ℕ) (ht : t ≤ n+1) :
    eLpNorm (h.kPair t) 2 μ₀ ≤ ENNReal.ofReal (((t+1 : ℕ) : ℝ) * L ^ 2) := by
  refine convolution_lp (A := h.spatial.spatialSpace b₀) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    h.kJetLength h.kJetLength h.measurable_kJetLength h.measurable_kJetLength t
    (sq_nonneg L) ?_
  intro i hi
  have hb (x) : h.kJetLength 0 x ∈ Icc 0 L := ⟨Real.sqrt_nonneg _,h₀ x⟩
  by_cases ha : i ≤ n
  · by_cases hc : t-i ≤ n
    · rw [sq, ENNReal.ofReal_mul hk.nonneg]
      exact (four_mul_four (μ := μ₀) (h.measurable_kJetLength i) (h.measurable_kJetLength (t-i))).trans
        (mul_le_mul' (hk.four i ha) (hk.four (t-i) hc))
    rw [show t-i = n+1 by omega,show i = 0 by omega,sq]
    exact bounded_mul (μ := μ₀) hk.nonneg hb (hk.two n le_rfl)
  rw [show t-i = 0 by omega, show i = n+1 by omega,mul_comm,sq]
  exact bounded_mul (μ := μ₀) hk.nonneg hb (hk.two n le_rfl)

theorem kPair_four (hk : h.JetControl n L) (h₀ : ∀ p, h.kJetLength 0 p ≤ L) :
    eLpNorm (h.kPair 0) 4 μ₀ ≤ ENNReal.ofReal (L ^ 2) := by
  rw [h.kPair_zero,sq]
  exact bounded_mul (μ := μ₀) hk.nonneg (fun x => ⟨Real.sqrt_nonneg _,h₀ x⟩)
    (hk.four 0 (Nat.zero_le _))

/-- The order-zero exchange costs one product of fourth norms and
one cube of the sixth norm. There is no pointwise input. -/
theorem first_product_two (hk : h.JetControl 0 L) (hu : h.AmbientControl 1 L) :
    eLpNorm (ℛ 0 * h.kJetLength 0) 2 μ₀ ≤ ENNReal.ofReal (3^4 * (L^2 + 2 * L^3)) := by
  have hL := hk.nonneg
  have hm := h.measurable_kJetLength 0
  have hp (x) : 0 ≤ h.kJetLength 0 x := Real.sqrt_nonneg _
  have hf : eLpNorm (h.uJet 0 0 * h.kJetLength 0) 2 μ₀ ≤ ENNReal.ofReal (L^2) := by
    rw [sq,ENNReal.ofReal_mul hL]
    exact (four_mul_four (μ := μ₀) (h.measurable_uJet 0 0) hm).trans
      (mul_le_mul' (hu.four 0 (by decide)) (hk.four 0 le_rfl))
  refine weighted_sum (μ := μ₀) (by norm_num : (1:ℝ≥0∞) ≤ 2) (by positivity) (by norm_num)
    (sq_nonneg L) (pow_nonneg hL 3) ((h.measurable_uJet 0 0).mul hm) (hm.pow_const 3)
    hf (cube (μ := μ₀) hL hp (hk.six 0 le_rfl)) (fun x => mul_nonneg (Real.sqrt_nonneg _) (hp x)) ?_
  intro x
  refine (mul_le_mul_of_nonneg_right (h.gauss_dominated 0 x) (hp x)).trans_eq ?_
  rw [h.kPair_zero]
  simp only [Pi.mul_apply]
  change _ = 3^4 * (h.uJet 0 0 x * h.kJetLength 0 x + 2 * h.kJetLength 0 x ^ 3)
  ring

end Curvature.DivCurl.MaximalVacuum
