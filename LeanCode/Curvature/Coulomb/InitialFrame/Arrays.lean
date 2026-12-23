import Curvature.Coulomb.InitialFrame.Rotation

/-!
# Coordinate arrays of one-forms in the band `I/2 ≤ g ≤ 2I`

For Corollary `st:coulomb:initial`. The Christoffel correction to the coordinate derivatives of a
one-form is at most a multiple of `|Dg| |A|`. Together with the comparison of norms, which has the
constant `4` for the metric in the band, this transfers intrinsic bounds to `dx`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open CoordinateDensity (matrix form)
open Chart (christoffel)
open Harmonic (X volumeMeasure)
open Sobolev (axis classicalGradient)
open Canonical (band array_le component_le gradient_le symbol_le comparisonCost)

local notation "I" => 𝓘(ℝ, X)

/-! ### Sums of extended norms -/

theorem two_terms {W : Type*} [NormedAddCommGroup W] {f : X → W} {p q : X → ℝ} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : AEStronglyMeasurable p volume)
    (hq : AEStronglyMeasurable q volume) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (h : ∀ x, ‖f x‖ ≤ c * p x + d * q x) :
    eLpNorm f r volume ≤ ENNReal.ofReal c * eLpNorm p r volume +
      ENNReal.ofReal d * eLpNorm q r volume := by
  have he {a : ℝ} (ha : 0 ≤ a) (u : X → ℝ) : eLpNorm (fun x => a * u x) r volume =
      ENNReal.ofReal a * eLpNorm u r volume := by
    rw [← Real.enorm_of_nonneg ha]
    exact eLpNorm_const_smul a u r volume
  refine (eLpNorm_mono_real h).trans ?_
  refine (eLpNorm_add_le (hp.const_mul c) (hq.const_mul d) hr).trans_eq ?_
  rw [he hc, he hd]

theorem collect {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) {e s t : ℝ≥0∞}
    (hs : s ≤ ENNReal.ofReal b * e) (ht : t ≤ ENNReal.ofReal d * e) :
    ENNReal.ofReal a * s + ENNReal.ofReal c * t ≤ ENNReal.ofReal (a * b + c * d) * e := by
  rw [ENNReal.ofReal_add (mul_nonneg ha hb) (mul_nonneg hc hd), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul hc, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_right hs _) (mul_le_mul_right ht _)

/-! ### One-forms -/

section Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : BilinearField I X}

/-- The components of a one-form with values in any space. -/
theorem components_value (U : Field X V 1) (x : X) (j : Fin 3) :
    components U x j = U x (tupleAxis fun _ => j) := entry_refl U (fun _ => j) x

theorem components_smooth {U : Field X V 1} (hU : Smooth U) : ContDiff ℝ ∞ (components U) := by
  have h : components U = fun x => (WithLp.toLp 2 fun j => U x (tupleAxis fun _ => j) :
      Elliptic.Form V) := funext fun x => PiLp.ext fun j => components_value U x j
  rw [h]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => V).symm.contDiff.comp
    (contDiff_pi.mpr fun j => hU.entry (tupleAxis fun _ => j))

theorem components_le (U : Field X V 1) (x : X) : ‖components U x‖ ≤ 3 * ‖slotArray U x‖ := by
  refine (array_le (components U x) (norm_nonneg (slotArray U x)) fun j => ?_).trans_eq
    (by rw [Fintype.card_fin]; norm_num)
  rw [components_value]
  exact PiLp.norm_apply_le (slotArray U x) fun _ => j

theorem fderiv_components {U : Field X V 1} (hU : Smooth U) (x u : X) (j : Fin 3) :
    (fderiv ℝ (components U) x u) j = fderiv ℝ (fun y => U y (tupleAxis fun _ => j)) x u := by
  have h₂ := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) j).hasFDerivAt.comp x
    ((components_smooth hU).differentiable (by simp) x).hasFDerivAt).fderiv
  have h₃ : (fun y => U y (tupleAxis fun _ => j)) =
      ⇑(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) j) ∘ components U :=
    funext fun y => (components_value U y j).symm
  rw [h₃]
  exact (DFunLike.congr_fun h₂ u).symm

/-- The coordinate derivatives of a one-form in terms of its covariant derivative. -/
theorem components_gradient_le [FiniteDimensional ℝ V] (hg : IsRiemannian I g)
    (h : ∀ x, matrix g x ∈ band) {U : Field X V 1} (hU : Smooth U) (x : X) :
    ‖classicalGradient (components U) x‖ ≤
      9 * ‖slotArray (cov hg.toSmoothMetric U) x‖ +
        81 * (‖classicalGradient (matrix g) x‖ * ‖slotArray U x‖) := by
  let c : ℝ := ‖slotArray (cov hg.toSmoothMetric U) x‖ +
    9 * (‖classicalGradient (matrix g) x‖ * ‖slotArray U x‖)
  have hc : 0 ≤ c := by positivity
  have hj (i j : Fin 3) : ‖(fderiv ℝ (components U) x (axis i)) j‖ ≤ c := by
    let K' : Fin 1 → Fin 3 := fun _ => j
    have hK : (Fin.cons (axis i) (tupleAxis K') : Fin 2 → X) = tupleAxis (Fin.cons i K') := by
      refine funext fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    have h₁ := cov_cartesian hg hU x (axis i) (tupleAxis K')
    rw [eq_sub_iff_add_eq] at h₁
    rw [fderiv_components hU]
    refine (congrArg norm h₁.symm).trans_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · refine (congrArg (fun w : Fin 2 → X => ‖cov hg.toSmoothMetric U x w‖) hK).trans_le ?_
      exact PiLp.norm_apply_le (slotArray (cov hg.toSmoothMetric U) x) (Fin.cons i K')
    · rw [Fin.sum_univ_one]
      refine (congrArg norm (update_axes (U x) (tupleAxis K') 0 _)).trans_le ?_
      refine (norm_sum_le _ _).trans ?_
      have hs (p : Fin 3) : ‖christoffel (form g) x (axis i) (tupleAxis K' 0) p •
          U x (update (tupleAxis K') 0 (axis p))‖ ≤
            3 * ‖classicalGradient (matrix g) x‖ * ‖slotArray U x‖ := by
        rw [norm_smul]
        refine mul_le_mul (symbol_le hg h x i (K' 0) p) ?_ (norm_nonneg _) (by positivity)
        have he : (update (tupleAxis K') 0 (axis p) : Fin 1 → X) = tupleAxis fun _ => p := by
          funext j
          rw [Fin.fin_one_eq_zero j, update_self]
          rfl
        exact (congrArg (fun w : Fin 1 → X => ‖U x w‖) he).trans_le
          (PiLp.norm_apply_le (slotArray U x) fun _ => p)
      refine (Finset.sum_le_sum fun p _ => hs p).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  refine (gradient_le (c := 3 * c) fun i => ?_).trans_eq (by ring)
  exact (array_le (fderiv ℝ (components U) x (axis i)) hc (hj i)).trans_eq
    (by rw [Fintype.card_fin]; norm_num)

/-- The coordinate gradient of a function in terms of the array of its differential. -/
theorem gradient_differential_le {f : X → V} (x : X) :
    ‖classicalGradient f x‖ ≤ 3 * ‖slotArray (differential f) x‖ := by
  refine gradient_le fun i => ?_
  have h := PiLp.norm_apply_le (slotArray (differential f) x) fun _ => i
  rw [slotArray_apply, differential_apply, mvfderiv, mfderiv_eq_fderiv] at h
  exact h

end Forms

/-! ### Transfer to the coordinate measure -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {g : BilinearField I X} {k : Field X ℝ 2} {i : ℕ} {p : ℝ≥0∞}

theorem SmallDatum.array_norm (h : SmallDatum g k) {U : Field X V i} (hp : 1 ≤ p)
    (hU : Mem h.riemannian p U) {N : ℝ} (hN : 0 ≤ N)
    (hs : size h.riemannian p U ≤ N * (eta g k).toReal) :
    eLpNorm (slotArray U) p volume ≤ ENNReal.ofReal (comparisonCost i * N) * eta g k := by
  refine (norm_comparison h.riemannian (by norm_num : (1:ℝ) ≤ 4) h.comparable hp U).2.trans ?_
  change ENNReal.ofReal (comparisonCost i) * _ ≤ _
  rw [ENNReal.ofReal_mul (Canonical.comparisonCost_pos i).le, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_toReal hU.finite.ne]
  refine (ENNReal.ofReal_le_ofReal hs).trans_eq ?_
  rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_toReal h.datum.eta_lt_top.ne]

end Curvature.Coulomb.InitialFrame
