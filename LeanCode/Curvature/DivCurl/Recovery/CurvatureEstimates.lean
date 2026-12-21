import Curvature.DivCurl.Recovery.CurvatureEstimates.Quadratic
import Curvature.DivCurl.Recovery.Commute
import Curvature.DivCurl.Recovery.Restrict.Estimates

/-!
# Completed curvature estimates for intrinsic recovery

In Steps 2 and 3 of `st:a21-intrinsic-recovery:bounds`, expand the
curvature action by the order of the derivative falling on curvature.
At positive order the undifferentiated curvature pairs with the top
factor in fourth norm. Every other curvature factor pairs with a
pointwise bound. The final Ricci trace uses the differentiated Gauss
bound after the first pointwise estimate for k has been obtained.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Recovery.Commute Recovery.Estimates
open Harmonic (X)

def gaussCost (n : ℕ) (L : ℝ) : ℝ :=
  3 ^ (4+(n+1)) * (uJetCost n L + 2 * 2^(n+1) * (((n+1+1 : ℕ) : ℝ) * L ^ 2))

theorem gaussCost_nonneg (n : ℕ) (L : ℝ) : 0 ≤ gaussCost n L := by
  have := uJetCost_nonneg n L
  unfold gaussCost
  positivity

private def actionCost (n : ℕ) (L : ℝ) : ℝ :=
  if n = 0 then 3^4 * (L^2 + 2 * |L|^3) else |L| * gaussCost n L

private theorem actionCost_nonneg (n : ℕ) (L : ℝ) : 0 ≤ actionCost n L := by
  have := gaussCost_nonneg n L
  unfold actionCost
  split <;> positivity

def rhsCost (n : ℕ) (L : ℝ) : ℝ :=
  uJetCost n L + 3 * cost n * (((n+1 : ℕ) : ℝ) * actionCost n L)

theorem rhsCost_nonneg (n : ℕ) (L : ℝ) : 0 ≤ rhsCost n L := by
  have := uJetCost_nonneg n L
  have := actionCost_nonneg n L
  have := cost_nonneg n
  unfold rhsCost
  positivity

def ricciCost (n : ℕ) (L : ℝ) : ℝ :=
  3 ^ (2+(n+1)) * 3 * gaussCost n L

theorem ricciCost_nonneg (n : ℕ) (L : ℝ) : 0 ≤ ricciCost n L :=
  mul_nonneg (by positivity) (gaussCost_nonneg n L)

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
local notation "ℛ" => length (M := M) h.spatial (curvature_regular h.spatial)
local notation "Err" => error (M := M) h.spatial (h.k_smooth Initial.basis)

private theorem measurable_error (t : ℕ) :
    Measurable (α := h.spatial.spatialSpace b₀) (Err t) :=
  convolution_measurable (A := h.spatial.spatialSpace b₀) ℛ h.kJetLength
    h.measurable_curvature_length h.measurable_kJetLength t

theorem measurable_rhs (t : ℕ) :
    Measurable (α := h.spatial.spatialSpace b₀) (rhs (M := M) h t) := by
  have hm := h.spatial.spatialVolume_measurable b₀
    (h.spatial.continuous_tensorNorm_regular
      (h.spatial.covJets_regular (h.U_regular Initial.basis 0 {3}).coarea (t+1))).measurable
  exact hm.add ((measurable_const (a := 3 * cost t)).mul (h.measurable_error t))

private theorem gauss_lp {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℕ} (ht : t ≤ n+1)
    (hu : eLpNorm (h.uJet 0 t) p μ₀ ≤ ENNReal.ofReal (uJetCost n L))
    (hk : eLpNorm (h.kPair t) p μ₀ ≤ ENNReal.ofReal (((t+1 : ℕ) : ℝ) * L ^ 2)) :
    eLpNorm (ℛ t) p μ₀ ≤ ENNReal.ofReal (gaussCost n L) := by
  have hU := uJetCost_nonneg n L
  have hd := weighted_sum hp (by positivity : 0 ≤ (3:ℝ)^(4+t))
    (by positivity : 0 ≤ (2:ℝ) * 2^t) hU (by positivity : 0 ≤ ((t+1 : ℕ) : ℝ) * L ^ 2)
    (h.measurable_uJet 0 t) (h.measurable_kPair t) hu hk
    (fun x => length_nonneg h.spatial (curvature_regular h.spatial) x t) (h.gauss_dominated t)
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold gaussCost
  gcongr <;> norm_num

variable (hk : h.JetControl n L) (hu : h.AmbientControl (n+1) L)
include hk hu

theorem gauss_two (h₀ : ∀ p, h.kJetLength 0 p ≤ L) (t : ℕ) (ht : t ≤ n+1) :
    eLpNorm (ℛ t) 2 μ₀ ≤ ENNReal.ofReal (gaussCost n L) :=
  h.gauss_lp (by norm_num) ht (h.uJet_two hk hu 0 t (by omega)) (h.kPair_two hk h₀ t ht)

theorem gauss_four (h₀ : ∀ p, h.kJetLength 0 p ≤ L) :
    eLpNorm (ℛ 0) 4 μ₀ ≤ ENNReal.ofReal (gaussCost n L) := by
  refine h.gauss_lp (by norm_num) (Nat.zero_le _) (h.uJet_four hk hu 0 0 (by omega)) ?_
  simpa only [Nat.zero_add,Nat.cast_one,one_mul] using h.kPair_four hk h₀

private theorem action_two (i : ℕ) (hi : i ≤ n) :
    eLpNorm (ℛ i * h.kJetLength (n-i)) 2 μ₀ ≤ ENNReal.ofReal (actionCost n L) := by
  by_cases hn : n = 0
  · subst n
    rw [show i = 0 by omega,actionCost,if_pos rfl,abs_of_nonneg hk.nonneg]
    exact h.first_product_two hk hu
  have h₀ := hk.sup 0 (by omega)
  rw [actionCost,if_neg hn,abs_of_nonneg hk.nonneg,mul_comm (ℛ i)]
  by_cases hi₀ : i = 0
  · subst i
    rw [Nat.sub_zero,ENNReal.ofReal_mul hk.nonneg]
    exact (four_mul_four (μ := μ₀) (h.measurable_kJetLength n)
      (h.measurable_curvature_length 0)).trans
        (mul_le_mul' (hk.four n le_rfl) (h.gauss_four hk hu h₀))
  exact bounded_mul (μ := μ₀) hk.nonneg
    (fun x => ⟨Real.sqrt_nonneg _,hk.sup (n-i) (by omega) x⟩)
    (h.gauss_two hk hu h₀ i (by omega))

theorem rhs_two : eLpNorm (rhs h n) 2 μ₀ ≤ ENNReal.ofReal (rhsCost n L) := by
  have he : eLpNorm (Err n) 2 μ₀ ≤ ENNReal.ofReal (((n+1 : ℕ) : ℝ) * actionCost n L) :=
    convolution_lp (A := h.spatial.spatialSpace b₀) (by norm_num) ℛ h.kJetLength
      h.measurable_curvature_length h.measurable_kJetLength n (actionCost_nonneg _ _)
      (h.action_two hk hu)
  have hc := cost_nonneg n
  have ha := actionCost_nonneg n L
  have hb (x) : rhs h n x ≤ 1 * (h.uJet 0 (n+1) x + 3 * cost n * Err n x) := by
    rw [one_mul,rhs]
    exact add_le_add (h.U_length_le_uJet 0 (n+1) {3} x) le_rfl
  have hd := weighted_sum (by norm_num : (1:ℝ≥0∞) ≤ 2) zero_le_one
    (by positivity : 0 ≤ 3 * cost n) (uJetCost_nonneg n L)
    (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ) * actionCost n L)
    (h.measurable_uJet 0 (n+1)) (h.measurable_error n)
    (h.uJet_two hk hu 0 (n+1) (by omega)) he (rhs_nonneg h n) hb
  simpa only [one_mul,rhsCost] using! hd

theorem ricci_two (h₀ : ∀ p, h.kJetLength 0 p ≤ L) (t : ℕ) (ht : t ≤ n+1) :
    eLpNorm (fun x => h.spatial.tensorNorm (h.spatial.ricciJetTensor t x)) 2 μ₀ ≤
      ENNReal.ofReal (ricciCost n L) := by
  have he (x) : h.spatial.tensorNorm (h.spatial.ricciJetTensor t x) ≤
      3 ^ (2+t) * 3 * ℛ t x := by
    rw [mul_assoc]
    exact Recovery.Commute.ricci_bound h.spatial t x
  refine (dominated (μ := μ₀) (by positivity : 0 ≤ (3:ℝ) ^ (2+t) * 3) (h.gauss_two hk hu h₀ t ht)
    (fun x => Real.sqrt_nonneg _) he).trans (ENNReal.ofReal_le_ofReal ?_)
  have := gaussCost_nonneg n L
  unfold ricciCost
  gcongr
  norm_num

end Curvature.DivCurl.MaximalVacuum
