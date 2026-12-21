import Curvature.ClassicalLapse.KineticBound.Limit
import Curvature.Measure.Holder

/-!
# Sharp product bounds for the kinetic derivative

Apply Hölder to the Ricci and boundary terms separately. There is
no global integrability requirement on the unweighted second form.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic

theorem integral_product {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f g h : M → ℝ} {a D : ℝ} (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hb : eLpNorm g 2 μ ≤ ENNReal.ofReal a)
    (hbound : ∀ x, |h x| ≤ D * ‖f x‖ * ‖g x‖) :
    |∫ x, h x ∂μ| ≤ D * (eLpNorm f 2 μ).toReal * a := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← Real.enorm_eq_ofReal_abs,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hD,
    ENNReal.ofReal_toReal hf.2.ne]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact (eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) hf.1 hg hD
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hbound x))).trans (mul_le_mul_right hb _)

open Harmonic (X volumeMeasure laplacian)
open Hilbert (ControlledEnds)
open Hilbert.EndProfile (standard standard_profile)
local notation "I" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {R Λ L a : ℝ} (A : ControlledEnds hg 1 R Λ) {f v r n U V : M → ℝ}

theorem localized (hL : 2*R ≤ L) (ha : 0 ≤ a) (hf : Continuous f)
    (hr : AEStronglyMeasurable r (volumeMeasure hg))
    (h₂ : eLpNorm r 2 (volumeMeasure hg) ≤ ENNReal.ofReal a)
    (hn : ContMDiff I S ∞ n) (hp : ∀ x, n x ∈ Ioc (0:ℝ) 1) (hΔ : ∀ x, 0 ≤ laplacian hg n x)
    (hu : ∀ x, |U x| ≤ f x * r x)
    (hv : ∀ x, |V x| ≤ f x * hg.differentialNorm (A.cutoff standard L) x * hg.differentialNorm n x)
    (he : (∫ x, A.cutoff standard L x ^ 4 * v x ∂volumeMeasure hg) =
      2 * ((∫ x, A.cutoff standard L x ^ 4 * U x ∂volumeMeasure hg) +
        4 * ∫ x, A.cutoff standard L x ^ 3 * V x ∂volumeMeasure hg)) :
    |∫ x, A.cutoff standard L x ^ 4 * v x ∂volumeMeasure hg| ≤
      2 * (eLpNorm (fun x => A.cutoff standard L x ^ 2 * f x) 2 (volumeMeasure hg)).toReal *
        (a + error Λ L) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  let η := A.cutoff standard L
  let w := fun x => η x ^ 2 * f x
  let μ := volumeMeasure hg
  have hc : ContMDiff I S ∞ η := A.cutoff_smooth standard_profile hL
  have hk : HasCompactSupport η := A.cutoff_compact standard_profile hL
  have hη (x) : η x ∈ Icc (0:ℝ) 1 := A.cutoff_range standard_profile L x
  have hk₂ : HasCompactSupport (fun x => η x ^ 2) := hk.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have hw : MemLp w 2 μ :=
    ((hc.continuous.pow 2).mul hf).memLp_of_hasCompactSupport
      (hk₂.mul_right (f' := f))
  have hl : 0 < L := by linarith [A.radius]
  have h₁ : |∫ x, η x ^ 4 * U x ∂μ| ≤ 1 * (eLpNorm w 2 μ).toReal * a := by
    refine integral_product hw hr ha zero_le_one h₂ fun x => ?_
    have he := (hη x).1
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ η x ^ 4),one_mul,
      show w x = η x ^ 2 * f x from rfl,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_assoc]
    have h' := (hu x).trans ((le_abs_self _).trans_eq (abs_mul _ _))
    exact mul_le_mul (pow_le_pow_of_le_one he (hη x).2 (by decide : 2 ≤ 4))
      h' (abs_nonneg _) (sq_nonneg _)
  have hd := gradientCost_nonneg Λ
  have hs := shellCost_nonneg A.one
  have hb := (local_lapse hg hc hk (fun x => (hη x).1) hn hp hΔ).trans
    (mul_le_mul_right (cutoff_two A hL) _)
  rw [show (2:ℝ≥0∞) * ENNReal.ofReal (shellCost Λ * √L) =
    ENNReal.ofReal (2*(shellCost Λ * √L)) by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]] at hb
  have h₃ : |∫ x, η x ^ 3 * V x ∂μ| ≤ gradientCost Λ / L * (eLpNorm w 2 μ).toReal *
      (2 * (shellCost Λ * √L)) := by
    refine integral_product hw
      (hc.continuous.mul (hg.continuous_differentialNorm (hn.of_le (by simp)))).aestronglyMeasurable
      (by positivity) (by positivity) hb fun x => ?_
    have he := (hη x).1
    have hc' := hg.differentialNorm_nonneg η x
    have hn' := hg.differentialNorm_nonneg n x
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ η x ^ 3),
      show w x = η x ^ 2 * f x from rfl,norm_mul,Real.norm_of_nonneg (sq_nonneg _),
      Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg he hn')]
    exact (mul_le_mul_of_nonneg_left ((hv x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (Real.le_norm_self _) (cutoff_point A hL x)
        hc' (norm_nonneg _)) hn')) (by positivity : 0 ≤ η x ^ 3)).trans_eq (by ring)
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx := (abs_add_le (∫ x, η x ^ 4 * U x ∂μ) (4 * ∫ x, η x ^ 3 * V x ∂μ))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hx
  have hh := hx.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ (by norm_num)))
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  have hL' := Real.sqrt_pos.mpr hl
  change 2 * (1 * _ * a + 4 * _) = 2 * (eLpNorm w 2 μ).toReal * (a + error Λ L)
  unfold error
  field_simp
  ring_nf
  all_goals rw [Real.sq_sqrt hl.le]

end Curvature.ClassicalLapse.Kinetic
