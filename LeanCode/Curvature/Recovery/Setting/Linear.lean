import Curvature.LeafHessian.Frame
import Curvature.LeafHessian.Poisson
import Curvature.LeafInverse.Chart
import Curvature.Strategy.Inverse
import Curvature.Weighted.Elliptic.Low.Length

/-!
# Linearity of the scalar weak inverse

Auxiliary facts for item (4) of `st:remainder-flux:setting`. Weak differentials on a leaf and weak
solutions with the norm conditions `u ∈ L⁶`, `du ∈ L²` form a linear relation. Hence the scalar
inverse of `c f` is `c u` for every real `c ≠ 0`. If one source has an inverse, then zero is the
inverse of zero.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Green (Covector WeakDifferential covectorLength entries pair)
open Harmonic (X volumeMeasure)
open Strategy (IsInverse WeakPoisson pairing)

local notation "I" => 𝓘(ℝ,X)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] {b : BilinearField I N}

/-- The covector field `q + a q'`. -/
def shift (a : ℝ) (q q' : Covector N) : Covector N := fun x => q x + a • q' x

theorem pair_shift (a : ℝ) (q q' β : Covector N) (x : N) :
    pair b (shift a q q') β x = pair b q β x + a * pair b q' β x := rfl

section Pointwise

variable [IsManifold I ∞ N] (hb : IsRiemannian I b)
include hb

theorem shift_sq (a : ℝ) (q q' : Covector N) (x : N) : covectorLength b (shift a q q') x ^ 2 =
    covectorLength b q x ^ 2 + 2 * a * pair b q q' x + a ^ 2 * covectorLength b q' x ^ 2 := by
  rw [Green.covectorLength_sq hb,Green.covectorLength_sq hb,Green.covectorLength_sq hb,pair_shift,
    Green.pair_symm hb q (shift a q q'),Green.pair_symm hb q' (shift a q q'),pair_shift,pair_shift,
    Green.pair_symm hb q' q]
  ring

theorem length_shift (a : ℝ) (q q' : Covector N) (x : N) :
    covectorLength b (shift a q q') x ≤ covectorLength b q x + |a| * covectorLength b q' x := by
  have h₀ : 0 ≤ covectorLength b q x := Real.sqrt_nonneg _
  have h₁ : 0 ≤ covectorLength b q' x := Real.sqrt_nonneg _
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  have h₂ : a * pair b q q' x ≤ |a| * (covectorLength b q x * covectorLength b q' x) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
      (LeafInverse.pair_abs_le hb q q' x) (abs_nonneg a)))
  rw [shift_sq hb]
  nlinarith only [h₂,sq_abs a]

end Pointwise

section Weak

variable [IsManifold I ∞ N] [T2Space N] [SecondCountableTopology N] [MeasurableSpace N]
  [BorelSpace N] {hb : IsRiemannian I b} {u w : N → ℝ} {q q' : Covector N}

omit [T2Space N] in
/-- The length of a covector field with measurable chart entries is measurable. -/
theorem length_measurable (h : WeakDifferential hb univ u q) :
    AEStronglyMeasurable (covectorLength b q) (volumeMeasure hb) :=
  Weighted.Elliptic.covector_measurable hb q fun χ hχ i =>
    h.differential.measurable χ hχ (subset_univ _) i

omit [T2Space N] in
theorem shift_measurable (h : WeakDifferential hb univ u q) (h' : WeakDifferential hb univ w q')
    (a : ℝ) : AEStronglyMeasurable (covectorLength b (shift a q q')) (volumeMeasure hb) :=
  Weighted.Elliptic.covector_measurable hb _ fun χ hχ i =>
    (h.differential.measurable χ hχ (subset_univ _) i).add
      ((h'.differential.measurable χ hχ (subset_univ _) i).const_mul a)

omit [T2Space N] in
/-- Weak differentials are linear. -/
theorem weak_shift (h : WeakDifferential hb univ u q) (h' : WeakDifferential hb univ w q')
    (a : ℝ) : WeakDifferential hb univ (fun x => u x + a * w x) (shift a q q') where
  isOpen := isOpen_univ
  value K hK hc := (h.value K hK hc).add ((h'.value K hK hc).const_mul a)
  differential := {
    length := fun K hK hc =>
      ((h.differential.length K hK hc).add ((h'.differential.length K hK hc).const_mul |a|)).mono'
        (shift_measurable h h' a).restrict (.of_forall fun x =>
          (Real.norm_of_nonneg (Real.sqrt_nonneg _)).le.trans (length_shift hb a q q' x))
    measurable := fun χ hχ hs i => (h.differential.measurable χ hχ hs i).add
      ((h'.differential.measurable χ hχ hs i).const_mul a) }
  chart χ hχ hs i := (h.chart χ hχ hs i).add ((h'.chart χ hχ hs i).smul a)

/-- The pairing with a compact smooth test is integrable. -/
theorem pair_test (h : WeakDifferential hb univ u q)
    (h₂ : MemLp (covectorLength b q) 2 (volumeMeasure hb)) {φ : N → ℝ}
    (hφ : Green.Test univ ∞ φ) : Integrable (pair b q (mvfderiv I φ)) (volumeMeasure hb) := by
  have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ φ := contMDiffOn_univ.mp hφ.1
  have hk : HasCompactSupport φ := hφ.2.comp_homeomorph (Homeomorph.Set.univ N).symm
  have hd := LeafHessian.classical_differential hb hs
  have hi : Integrable (fun x => covectorLength b (mvfderiv I φ) x ^ 2) (volumeMeasure hb) :=
    (LeafHessian.laplacian_pairing hb hs hs hk).2.1.congr
      (.of_forall fun x => (Green.covectorLength_sq hb _ x).symm)
  have he (x : N) : pair b q (mvfderiv I φ) x = 1 / 2 * (covectorLength b
      (shift 1 q (mvfderiv I φ)) x ^ 2 - covectorLength b q x ^ 2 -
        covectorLength b (mvfderiv I φ) x ^ 2) := by
    rw [shift_sq hb]
    ring
  refine (h₂.integrable_sq.add hi).mono' ?_ (.of_forall fun x => ?_)
  · refine AEStronglyMeasurable.congr ?_ (.of_forall fun x => (he x).symm)
    exact ((((shift_measurable h hd 1).pow 2).sub ((length_measurable h).pow 2)).sub
      ((length_measurable hd).pow 2)).const_mul _
  · have h₀ := LeafInverse.pair_abs_le hb q (mvfderiv I φ) x
    rw [Real.norm_eq_abs]
    refine h₀.trans ?_
    change _ ≤ covectorLength b q x ^ 2 + covectorLength b (mvfderiv I φ) x ^ 2
    nlinarith only [sq_nonneg (covectorLength b q x - covectorLength b (mvfderiv I φ) x),
      sq_nonneg (covectorLength b q x),sq_nonneg (covectorLength b (mvfderiv I φ) x)]

variable {F G : (N → ℝ) → ℝ}

/-- Weak solutions in the solution class are linear. -/
theorem poisson_shift (h : WeakPoisson hb F u) (h' : WeakPoisson hb G w) (a : ℝ) :
    WeakPoisson hb (fun φ => F φ + a * G φ) fun x => u x + a * w x := by
  obtain ⟨h₆,q,hq,h₂,he⟩ := h
  obtain ⟨h₆',q',hq',h₂',he'⟩ := h'
  refine ⟨h₆.add (h₆'.const_mul a),shift a q q',weak_shift hq hq' a,?_,fun φ hφ => ?_⟩
  · exact (h₂.add (h₂'.const_mul |a|)).mono' (shift_measurable hq hq' a) (.of_forall fun x =>
      (Real.norm_of_nonneg (Real.sqrt_nonneg _)).le.trans (length_shift hb a q q' x))
  · simp only [pair_shift]
    rw [integral_add (pair_test hq h₂ hφ) ((pair_test hq' h₂' hφ).const_mul a),
      integral_const_mul,he φ hφ,he' φ hφ]

/-- The inverse of `c F` is `c u`. -/
theorem inverse_smul (h : IsInverse hb F u) {c : ℝ} (hc : c ≠ 0) :
    IsInverse hb (fun φ => c * F φ) fun x => c * u x := by
  have key {F : (N → ℝ) → ℝ} {u : N → ℝ} (h : WeakPoisson hb F u) (c : ℝ) :
      WeakPoisson hb (fun φ => c * F φ) fun x => c * u x := by
    have h₀ := poisson_shift h h (c - 1)
    have h₁ : (fun φ => F φ + (c - 1) * F φ) = fun φ => c * F φ := funext fun _ => by ring
    have h₂ : (fun x => u x + (c - 1) * u x) = fun x => c * u x := funext fun _ => by ring
    rwa [h₁,h₂] at h₀
  refine ⟨key h.solution c,fun w hw => ?_⟩
  have h₀ := key hw c⁻¹
  have h₁ : (fun φ => c⁻¹ * (c * F φ)) = F := funext fun _ => inv_mul_cancel_left₀ hc _
  rw [h₁] at h₀
  exact (h.unique _ h₀).mono fun x hx => (inv_mul_eq_iff_eq_mul₀ hc).mp hx

/-- If some source has an inverse, then the inverse of zero is zero. -/
theorem inverse_zero (h : IsInverse hb F u) : IsInverse hb (fun _ => 0) fun _ => 0 := by
  refine ⟨?_,fun w hw => ?_⟩
  · have h₀ := poisson_shift h.solution h.solution (-1)
    have h₁ : (fun φ => F φ + -1 * F φ) = fun _ => 0 := funext fun _ => by ring
    have h₂ : (fun x => u x + -1 * u x) = fun _ => 0 := funext fun _ => by ring
    rwa [h₁,h₂] at h₀
  · have h₀ := poisson_shift h.solution hw 1
    have h₁ : (fun φ => F φ + 1 * (0:ℝ)) = F := funext fun _ => by ring
    rw [h₁] at h₀
    refine (h.unique _ h₀).mono fun x hx => ?_
    have hx' : u x + 1 * w x = u x := hx
    change w x = 0
    linarith

end Weak

end Curvature.Recovery
