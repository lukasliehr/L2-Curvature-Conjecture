import Curvature.DivCurl.Recovery.Restrict.Estimates.Convolution

/-!
# Completed norm estimates for iterated spatial restrictions

For `st:a21-intrinsic-recovery:bounds`, induct on the number of spatial
derivatives of the restricted ambient jet. At total order at most n+1
every error is a product of two fourth-norm factors. Up to order n
the second-form factor is bounded pointwise, giving a fourth norm
for the product. This includes n = 0 without a supremum bound on k.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Harmonic (X)
open Recovery.Commute

private def growth (n : ℕ) (L : ℝ) : ℝ :=
  1 + restrictionCost n n * (1 + ((n+1 : ℕ) : ℝ) * |L|)

private theorem one_le_growth (n : ℕ) (L : ℝ) : 1 ≤ growth n L :=
  le_add_of_nonneg_right (mul_nonneg (restrictionCost_nonneg _ _) (by positivity))

private def orderCost (n : ℕ) (L : ℝ) (t : ℕ) : ℝ := growth n L ^ t * |L|

private theorem orderCost_nonneg (n : ℕ) (L : ℝ) (t : ℕ) : 0 ≤ orderCost n L t :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_growth n L)) _) (abs_nonneg _)

private theorem orderCost_mono (n : ℕ) (L : ℝ) : Monotone (orderCost n L) := by
  intro t t' htt'
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_growth n L) htt') (abs_nonneg _)

private theorem next_cost {a t n : ℕ} {L : ℝ} (ha : a+t ≤ n) (hL : 0 ≤ L) :
    restrictionCost a t *
        (orderCost n L t + ((t+1 : ℕ) : ℝ) * (L * orderCost n L t)) ≤
      orderCost n L (t+1) := by
  have ha' : a ≤ n := by omega
  have ht : t ≤ n := by omega
  have hr : restrictionCost a t ≤ restrictionCost n n := by
    unfold restrictionCost
    gcongr <;> norm_num
  have hc : restrictionCost a t * (1 + ((t+1 : ℕ) : ℝ) * L) ≤ growth n L := by
    unfold growth
    rw [abs_of_nonneg hL]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul hr (by gcongr) (by positivity) (restrictionCost_nonneg _ _)
  have he : orderCost n L (t+1) = growth n L * orderCost n L t := by
    rw [orderCost,pow_succ',mul_assoc,orderCost]
  rw [he,← mul_assoc (((t+1 : ℕ) : ℝ)),← one_add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (orderCost_nonneg _ _ _)

/-- A single coefficient for both exponents and all allowed pairs of
ambient order and subsequent spatial order. -/
def uJetCost (n : ℕ) (L : ℝ) := orderCost n L (n+1)

theorem uJetCost_nonneg (n : ℕ) (L : ℝ) : 0 ≤ uJetCost n L :=
  orderCost_nonneg _ _ _

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace K Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {n : ℕ} {L : ℝ}

local notation "μ₀" => h.spatial.spatialVolume b₀

private theorem uJet_succ_lp {p : ℝ≥0∞} (hp : 1 ≤ p) {a t : ℕ} (hat : a+t ≤ n)
    (hL : 0 ≤ L)
    (h₁ : eLpNorm (h.uJet (a+1) t) p μ₀ ≤ ENNReal.ofReal (orderCost n L t))
    (h₂ : ∀ i ≤ t, eLpNorm (h.kJetLength i * h.uJet a (t-i)) p μ₀ ≤
      ENNReal.ofReal (L * orderCost n L t)) :
    eLpNorm (h.uJet a (t+1)) p μ₀ ≤ ENNReal.ofReal (orderCost n L (t+1)) := by
  have hY := orderCost_nonneg n L t
  have hE : eLpNorm (h.uError a t) p μ₀ ≤
      ENNReal.ofReal (((t+1 : ℕ) : ℝ) * (L * orderCost n L t)) :=
    convolution_lp (A := h.spatial.spatialSpace b₀) hp h.kJetLength (h.uJet a)
      h.measurable_kJetLength (h.measurable_uJet a) t (by positivity) h₂
  have hd : eLpNorm (h.uJet a (t+1)) p μ₀ ≤ ENNReal.ofReal (restrictionCost a t) *
      eLpNorm (h.uJet (a+1) t + h.uError a t) p μ₀ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    rw [Pi.add_apply,Real.norm_of_nonneg (h.uJet_nonneg _ _ _),
      Real.norm_of_nonneg (add_nonneg (h.uJet_nonneg _ _ _) (h.uError_nonneg _ _ _))]
    exact h.uJet_succ_le a t x
  refine hd.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal (next_cost hat hL)))
  rw [ENNReal.ofReal_mul (restrictionCost_nonneg _ _),ENNReal.ofReal_add hY (by positivity)]
  exact mul_le_mul_right ((eLpNorm_add_le (h.measurable_uJet _ _).aestronglyMeasurable
    (h.measurable_uError _ _).aestronglyMeasurable hp).trans (add_le_add h₁ hE)) _

variable (hk : h.JetControl n L) (hu : h.AmbientControl (n+1) L)
include hk hu

private theorem uJet_pair (a t : ℕ) :
    (a+t ≤ n+1 → eLpNorm (h.uJet a t) 2 μ₀ ≤ ENNReal.ofReal (orderCost n L t)) ∧
    (a+t ≤ n → eLpNorm (h.uJet a t) 4 μ₀ ≤ ENNReal.ofReal (orderCost n L t)) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    cases t with
    | zero =>
      simp only [uJet_zero, orderCost, pow_zero,one_mul,abs_of_nonneg hk.nonneg,Nat.add_zero]
      exact ⟨hu.two a,fun ha => hu.four a (by omega)⟩
    | succ t =>
      have lower (i : ℕ) (ha : a+t ≤ n) :
          eLpNorm (h.uJet a (t-i)) 4 μ₀ ≤ ENNReal.ofReal (orderCost n L t) :=
        ((ih (t-i) (by omega) a).2 (by omega)).trans
          (ENNReal.ofReal_le_ofReal (orderCost_mono n L (Nat.sub_le _ _)))
      constructor
      · intro ha
        refine h.uJet_succ_lp (by norm_num) (by omega) hk.nonneg
          ((ih t (by omega) (a+1)).1 (by omega)) ?_
        intro i hi
        rw [ENNReal.ofReal_mul hk.nonneg]
        exact (four_mul_four (μ := μ₀) (h.measurable_kJetLength i)
          (h.measurable_uJet a (t-i))).trans
            (mul_le_mul' (hk.four i (by omega)) (lower i (by omega)))
      · intro ha
        refine h.uJet_succ_lp (by norm_num) (by omega) hk.nonneg
          ((ih t (by omega) (a+1)).2 (by omega)) ?_
        intro i hi
        rw [ENNReal.ofReal_mul hk.nonneg]
        refine le_trans ?_ (mul_le_mul_right (lower i (by omega)) _)
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
        rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (length_nonneg _ _ _ _)]
        exact mul_le_mul_of_nonneg_right (hk.sup i (by omega) x) (norm_nonneg _)

theorem uJet_two (a t : ℕ) (hat : a+t ≤ n+1) :
    eLpNorm (h.uJet a t) 2 μ₀ ≤ ENNReal.ofReal (uJetCost n L) :=
  ((h.uJet_pair hk hu a t).1 hat).trans
    (ENNReal.ofReal_le_ofReal (orderCost_mono n L (by omega : t ≤ n+1)))

theorem uJet_four (a t : ℕ) (hat : a+t ≤ n) :
    eLpNorm (h.uJet a t) 4 μ₀ ≤ ENNReal.ofReal (uJetCost n L) :=
  ((h.uJet_pair hk hu a t).2 hat).trans
    (ENNReal.ofReal_le_ofReal (orderCost_mono n L (by omega : t ≤ n+1)))

end Curvature.DivCurl.MaximalVacuum
