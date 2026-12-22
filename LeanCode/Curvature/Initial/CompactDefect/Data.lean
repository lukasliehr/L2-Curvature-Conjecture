import Curvature.Initial.CompactDefect.Moments

/-!
# The scalar background and its multiplier

For `st:fd085-1:compact-defect` the pointwise bounds provide
absolute integrability at every spatial point. Only the essential
suprema are used in the quantitative estimates.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.CompactDefect
open Angular (Sphere Space σ)
open ScalarAssembly (BallSupport)
open Bounds (D Bounded)
open Differentiate (unit unit_measurable normalization)
open Inversion (Seed)
open FIO (Scalar)

def K := closedBall (0:Space) (3/2)

structure Data where
  p : Seed
  b₀ : Sphere → ℂ
  r : Space × Sphere → ℂ
  Q : ℝ
  phase : Measurable p
  background : Bounded (fun z : Space × Sphere => b₀ z.2)
  error : Bounded r
  affine : ∀ x ∉ K, ∀ w : Sphere, p (x,w) = ⟪x,w.val⟫_ℝ
  off : ∀ x ∉ K, ∀ w, r (x,w) = 0
  close : ∀ x, ∀ w : Sphere, |p (x,w) - ⟪x,w.val⟫_ℝ| ≤ Q

theorem ae_essential {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : MemLp f ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have he : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    rw [eLpNorm_exponent_top]
    exact enorm_ae_le_eLpNormEssSup f μ
  filter_upwards [he] with x hx
  simpa only [toReal_enorm] using ENNReal.toReal_mono h.2.ne hx

namespace Data
variable (d : Data)

def symbol (z : Space × Sphere) := d.b₀ z.2 + d.r z

theorem background_measurable : Measurable d.b₀ :=
  d.background.measurable.comp ((measurable_const (a := (0:Space))).prodMk measurable_id)

theorem bounded : Bounded d.symbol := by
  obtain ⟨B,hB,hb⟩ := d.background.bound
  obtain ⟨C,hC,hc⟩ := d.error.bound
  exact ⟨d.background.measurable.add d.error.measurable,B+C,add_nonneg hB hC,
    fun z => (norm_add_le ..).trans (add_le_add (hb z) (hc z))⟩

def T := Bounds.operator d.phase d.bounded

def backgroundNorm := (eLpNorm d.b₀ ⊤ σ).toReal
def remainderNorm := (eLpNorm d.r ⊤ (volume.prod σ)).toReal

theorem nonneg : 0 ≤ d.Q := (abs_nonneg _).trans (d.close 0 (unit 0))
theorem background_nonneg : 0 ≤ d.backgroundNorm := ENNReal.toReal_nonneg
theorem remainder_nonneg : 0 ≤ d.remainderNorm := ENNReal.toReal_nonneg

theorem background_ae : ∀ᵐ ξ ∂volume, ‖d.b₀ (unit ξ)‖ ≤ d.backgroundNorm := by
  obtain ⟨B,_,hb⟩ := d.background.bound
  exact ae_directions (measurableSet_le d.background_measurable.norm measurable_const)
    (ae_essential (memLp_top_of_bound d.background_measurable.aestronglyMeasurable B
      (.of_forall fun w => hb (0,w))))

theorem remainder_ae : ∀ᵐ x ∂volume, ∀ᵐ ξ ∂volume, ‖d.r (x,unit ξ)‖ ≤ d.remainderNorm := by
  obtain ⟨B,_,hb⟩ := d.error.bound
  have he : ∀ᵐ z ∂volume.prod σ, ‖d.r z‖ ≤ d.remainderNorm :=
    ae_essential (memLp_top_of_bound d.error.measurable.aestronglyMeasurable B (.of_forall hb))
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact ae_directions (measurableSet_le (d.error.measurable.comp
    (measurable_const.prodMk measurable_id)).norm measurable_const) hx

theorem angular_mem : MemLp (fun ξ => d.b₀ (unit ξ)) ⊤ volume :=
  memLp_top_of_bound (d.background_measurable.comp unit_measurable).aestronglyMeasurable
    d.backgroundNorm d.background_ae

def angular : Scalar →L[ℂ] Scalar :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (d.angular_mem.toLp _)

theorem angular_ae (f : Scalar) :
    ⇑(d.angular f) =ᵐ[volume] fun ξ => d.b₀ (unit ξ) * f ξ := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (d.angular_mem.toLp _) f
  filter_upwards [he,d.angular_mem.coeFn_toLp] with ξ h h'
  exact h.trans (by rw [h']; rfl)

theorem angular_bound (f : Scalar) : ‖d.angular f‖ ≤ d.backgroundNorm * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [d.angular_ae f,d.background_ae] with ξ he hb
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

def mul : D →ₗ[ℂ] D := d.angular.toLinearMap.restrict (p := D) (q := D) (by
  intro f hf
  obtain ⟨R,hR,hs⟩ := hf
  refine ⟨R,hR,?_⟩
  filter_upwards [hs,d.angular_ae f] with ξ he h hx
  exact h.trans (by rw [he hx,mul_zero]))

theorem mul_ae (f : D) : ⇑(d.mul f).val =ᵐ[volume] fun ξ => d.b₀ (unit ξ) * f.val ξ :=
  d.angular_ae f.val

end Data
end Curvature.Initial.CompactDefect
