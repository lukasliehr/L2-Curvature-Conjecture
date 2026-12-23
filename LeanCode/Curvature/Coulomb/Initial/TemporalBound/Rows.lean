import Curvature.Connection.Temporal.ChartEnergy
import Curvature.Connection.Temporal.FrameDerivatives
import Curvature.Connection.Temporal.PotentialArray

/-!
# The three Hölder rows and the estimates for one entry

For `st:fd038-2:initial-connection`. The products `XY` and `X²Z` are in `L^{6/5}`, `L^{12/11}` and
`L^{3/2}` with the exponents of the table. An entry u with `Δ_g u = f` has its first and second
derivatives bounded by these three norms of f, also in the frame.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb.Initial.TemporalBound

open Harmonic (X)
open Connection.Temporal (mul_ofReal add_ofReal frame_derivatives)
open Connection.Temporal.LeafEquation (scalar_product)
open Elliptic.ReferenceChart (classicalD classicalD_smooth Orthonormal dd_classical)
open Elliptic.ScalarChart (Metric Weak smooth_gradient)
open Sobolev (classicalGradient)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

theorem exponent {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p.toReal⁻¹ + q.toReal⁻¹ = r.toReal⁻¹) : p⁻¹ + q⁻¹ = r⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [hp,hq]) (by simp [hr]),
    ENNReal.toReal_add (by simp [hp]) (by simp [hq])]
  simpa only [ENNReal.toReal_inv] using h

/-- The three rows `(X,Y)` and `(X,X,Z)`. -/
theorem source_row {x y z : X → ℝ} (hx : AEStronglyMeasurable x volume)
    (hy : AEStronglyMeasurable y volume) (hz : AEStronglyMeasurable z volume) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : ∀ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm x p volume ≤ ENNReal.ofReal a)
    (h₂ : eLpNorm y 2 volume ≤ ENNReal.ofReal b) (h₃ : eLpNorm z 6 volume ≤ ENNReal.ofReal c)
    {p : ℝ≥0∞} (hp : p = 6/5 ∨ p = 12/11 ∨ p = 3/2) :
    eLpNorm (fun t => x t * y t + x t * (x t * z t)) p volume ≤
      ENNReal.ofReal (a * b + a * (a * c)) := by
  have key (p₁ q r : ℝ≥0∞) (hp : 1 ≤ p) (e₁ : p₁⁻¹ + 2⁻¹ = p⁻¹) (e₂ : q⁻¹ + 6⁻¹ = r⁻¹)
      (e₃ : q⁻¹ + r⁻¹ = p⁻¹) (m₁ : p₁ ∈ Icc (2:ℝ≥0∞) 6) (m₂ : q ∈ Icc (2:ℝ≥0∞) 6) :
      eLpNorm (fun t => x t * y t + x t * (x t * z t)) p volume ≤
        ENNReal.ofReal (a * b + a * (a * c)) := by
    refine (eLpNorm_add_le (hx.mul hy) (hx.mul (hx.mul hz)) hp).trans ?_
    refine add_ofReal (by positivity) (by positivity) ?_ ?_
    · exact (scalar_product e₁ hx hy).trans (mul_ofReal ha (h₁ _ m₁) h₂)
    · exact (scalar_product e₃ hx (hx.mul hz)).trans (mul_ofReal ha (h₁ _ m₂)
        ((scalar_product e₂ hx hz).trans (mul_ofReal ha (h₁ _ m₂) h₃)))
  have hle {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤) (h : u.toReal ≤ v.toReal) : u ≤ v :=
    (ENNReal.toReal_le_toReal hu hv).mp h
  rcases hp with rfl | rfl | rfl
  · refine key 3 3 2 (hle (by simp) (by finiteness) (by norm_num)) ?_ ?_ ?_
      ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ <;>
    exact exponent (by simp) (by simp) (by simp) (by norm_num)
  · refine key (12/5) (8/3) (24/13) (hle (by simp) (by finiteness) (by norm_num)) ?_ ?_ ?_
      ⟨hle (by simp) (by finiteness) (by norm_num),hle (by finiteness) (by simp) (by norm_num)⟩
      ⟨hle (by simp) (by finiteness) (by norm_num),hle (by finiteness) (by simp) (by norm_num)⟩ <;>
    exact exponent (by simp) (by simp) (by simp) (by norm_num)
  · refine key 6 4 (12/5) (hle (by simp) (by finiteness) (by norm_num)) ?_ ?_ ?_
      ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ <;>
    exact exponent (by simp) (by simp) (by simp) (by norm_num)

section Frame

variable {g e : X → Mat₃} (hg : Metric g) (he : ContDiff ℝ ∞ e) (ho : Orthonormal g e)
  {u : X → ℝ} (hu : ContDiff ℝ ∞ u)
include hg ho

/-- The frame derivative of a function in any exponent. -/
theorem frame_first (p : ℝ≥0∞) :
    eLpNorm (classicalD e u) p volume ≤ 2 * eLpNorm (classicalGradient u) p volume := by
  have hr : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (f := classicalD e u)
    (g := classicalGradient u) (c := 2) (.of_forall fun x => by
      rw [← Elliptic.ReferenceChart.read_classical]
      exact (hg.read_bounds ho (classicalGradient u) x).2.trans
        (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) p
  rwa [ENNReal.ofReal_ofNat] at h

include he hu in
/-- The second frame derivatives of a smooth function, with the exponents `(3,3,3/2)`. -/
theorem frame_second : eLpNorm (classicalD e (classicalD e u)) (3/2) volume ≤
    2 * eLpNorm (classicalGradient (classicalGradient u)) (3/2) volume +
      2 * (eLpNorm (classicalGradient e) 3 volume * eLpNorm (classicalGradient u) 3 volume) := by
  have hr : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₁ := smooth_gradient hu
  have h₀ : ContDiffOn ℝ 1 (classicalGradient u) ((⊤ : Elliptic.Region) : Set X) :=
    ((Elliptic.classicalGradient_smooth hu).of_le (by simp)).contDiffOn
  have h₂ : Elliptic.WeakGradient ⊤ (classicalGradient u)
      (classicalGradient (classicalGradient u)) :=
    ⟨(Sobolev.hasWeakDeriv_of_contDiffOn h₀ (Sobolev.axis 0)).source,
      fun i => Sobolev.hasWeakDeriv_of_contDiffOn h₀ (Sobolev.axis i)⟩
  have hd := (dd_classical he hu).symm.trans (Connection.Temporal.FrameDerivatives.dd_eq he h₁ h₂)
  have cG : Continuous (classicalGradient u) := (Elliptic.classicalGradient_smooth hu).continuous
  have cH : Continuous (classicalGradient (classicalGradient u)) :=
    (Elliptic.classicalGradient_smooth (Elliptic.classicalGradient_smooth hu)).continuous
  have cE : Continuous (classicalGradient e) := (Elliptic.classicalGradient_smooth he).continuous
  have hp : (1:ℝ≥0∞) ≤ 3/2 := (ENNReal.toReal_le_toReal (by simp) (by finiteness)).mp (by norm_num)
  refine (eLpNorm_mono_ae (g := fun x => 2 * ‖classicalGradient (classicalGradient u) x‖ +
    2 * (‖classicalGradient e x‖ * ‖classicalGradient u x‖)) ?_).trans ?_
  · filter_upwards [hd] with x hx
    rw [hx]
    refine (Connection.Temporal.FrameDerivatives.second_norm (e := e) _ _ x hg ho).trans
      (le_trans ?_ (le_abs_self _))
    have := mul_nonneg (norm_nonneg (classicalGradient e x)) (norm_nonneg (classicalGradient u x))
    nlinarith
  · have hc {F : X → ℝ} : eLpNorm (fun x => 2 * F x) (3/2) volume =
        2 * eLpNorm F (3/2) volume := by
      have h := eLpNorm_const_smul (2:ℝ) F (3/2) (volume : Measure X)
      rw [Real.enorm_eq_ofReal (by norm_num),ENNReal.ofReal_ofNat] at h
      exact h
    refine (eLpNorm_add_le (cH.norm.const_mul 2).aestronglyMeasurable
      ((cE.norm.mul cG.norm).const_mul 2).aestronglyMeasurable hp).trans ?_
    rw [hc,hc,eLpNorm_norm]
    refine add_le_add_right (mul_le_mul_right ?_ _) _
    refine (scalar_product (p₁ := 3) (p₂ := 3) (exponent (by simp) (by simp) (by simp)
      (by norm_num)) cE.norm.aestronglyMeasurable cG.norm.aestronglyMeasurable).trans ?_
    rw [eLpNorm_norm,eLpNorm_norm]

end Frame

end Curvature.Coulomb.Initial.TemporalBound
