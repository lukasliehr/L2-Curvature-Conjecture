import Curvature.FIO.CubeAverage.Overlap
import Curvature.FIO.CubeKernel

/-!
# Averaging over centres

Lemma `fio:cubes`. Integrate a jointly measurable restriction, using
the volume of its section in the centre variable to justify Fubini.
Only the a.e. identities for individual restricted inputs are needed.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.FIO.CubeAverage
open Initial.Bounds (D)
open CubeKernel (integrand)
open Sobolev (l2_norm_sq l2_sq_integrable)

theorem cube_finite {L : ℝ} (hL : 0 ≤ L) (ξ : X) : volume (cube L ξ) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (cube_subset hL ξ)) (measure_closedBall_lt_top)).ne

theorem sections {T : Type*} [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {A : T → Set X} {g : T → ℝ} {C : ℝ}
    (hj : MeasurableSet {p : X × T | p.1 ∈ A p.2})
    (hs : ∀ t, MeasurableSet (A t)) (hf : ∀ t, volume (A t) ≠ ⊤)
    (hb : ∀ t, volume.real (A t) ≤ C)
    (hm : Measurable g) (hi : Integrable g μ) (m : X → ℝ)
    (he : ∀ z, m z = ∫ t, (A t).indicator (fun _ => g t) z ∂μ) :
    Integrable m ∧ (∫ z, m z) = ∫ t, volume.real (A t) * g t ∂μ := by
  let F : X × T → ℝ := fun p => (A p.2).indicator (fun _ => g p.2) p.1
  have hF : Measurable F := by
    have eq : F = {p : X × T | p.1 ∈ A p.2}.indicator (g ∘ Prod.snd) := by
      ext p
      by_cases hp : p.1 ∈ A p.2 <;> simp [F, hp]
    exact eq ▸ (hm.comp measurable_snd).indicator hj
  have hiF : Integrable F (volume.prod μ) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨.of_forall fun t => ?_,?_⟩
    · exact (integrable_indicator_iff (hs t)).mpr (integrableOn_const (C := g t) (hf t))
    refine (hi.norm.const_mul C).mono' hF.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      (.of_forall fun t => ?_)
    have eq : (fun z => ‖F (z,t)‖) = (A t).indicator (fun _ => ‖g t‖) := by
      ext z
      by_cases hz : z ∈ A t <;> simp [F,hz]
    rw [eq,integral_indicator (hs t),setIntegral_const,smul_eq_mul,Real.norm_of_nonneg
      (mul_nonneg measureReal_nonneg (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
  rw [funext he]
  refine ⟨hiF.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun z t => F (z,t)) hiF]
  exact integral_congr_ae (.of_forall fun t => by
    simp only [F,integral_indicator (hs t),setIntegral_const,smul_eq_mul])

variable {L : ℝ} (hL : 0 < L)
include hL

theorem input (f : D) : Integrable (fun z => ‖(cut L z f).val‖ ^ 2) ∧
    (∫ z, ‖(cut L z f).val‖ ^ 2) = L ^ 3 * ‖f.val‖ ^ 2 := by
  have hj : MeasurableSet {p : X × X | p.1 ∈ cube L p.2} :=
    ((joint L).preimage continuous_swap).measurableSet
  have he (z : X) : ‖(cut L z f).val‖ ^ 2 =
      ∫ ξ : X, (cube L ξ).indicator (fun _ => ‖f.val ξ‖ ^ 2) z := by
    rw [l2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [cut_ae L z f] with ξ h
    rw [h]
    by_cases hξ : ξ ∈ cube L z
    · simp [hξ,mem_swap.mp hξ]
    · simp [hξ,mt mem_swap.mpr hξ]
  have hr := sections hj (measurable_cube L) (cube_finite hL.le)
    (fun ξ => (volume_cube hL.le ξ).le) ((Lp.stronglyMeasurable f.val).measurable.norm.pow_const 2)
    (l2_sq_integrable f.val) _ he
  simpa only [volume_cube hL.le,integral_const_mul,← l2_norm_sq] using hr

def common (b : ℝ) (p : X × X) := cube b p.1 ∩ cube b p.2

omit hL in
theorem joint_common (b : ℝ) : MeasurableSet {p : X × X × X | p.1 ∈ common b p.2} := by
  have h₁ : Continuous (fun p : X × X × X => (p.2.1,p.1)) := by fun_prop
  have h₂ : Continuous (fun p : X × X × X => (p.2.2,p.1)) := by fun_prop
  exact (((joint b).preimage h₁).inter ((joint b).preimage h₂)).measurableSet

omit hL in
theorem restrict_integrand (b : ℝ) (z : X) (G : X → X → ℂ) (f : D) :
    (fun p => (integrand G (cut b z f).val p).re) =ᵐ[volume]
      (fun p => (common b p).indicator (fun _ => (integrand G f.val p).re) z) := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cut_ae b z f),
    Measure.quasiMeasurePreserving_snd.ae (cut_ae b z f)] with p h₁ h₂
  unfold integrand
  rw [h₁,h₂]
  by_cases hp : p.1 ∈ cube b z
  · by_cases hq : p.2 ∈ cube b z
    · simp [common,hp,hq,mem_swap.mp hp,mem_swap.mp hq]
    · simp [common,hp,hq,mt mem_swap.mpr hq]
  · simp [common,hp,mt mem_swap.mpr hp]

def correction (G : X → X → ℂ) (f : D) := (∫ p, integrand G f.val p).re

theorem kernel {G : X → X → ℂ} (hG : Measurable (Function.uncurry G))
    (hi : ∀ f : D, Integrable (integrand G f.val)) (f : D) :
    Integrable (fun z => correction G (cut L z f)) ∧
    (∫ z, correction G (cut L z f)) =
      L ^ 3 * ∫ p : X × X, overlap L (p.1-p.2) * (integrand G f.val p).re := by
  have hs (p : X × X) : MeasurableSet (common L p) :=
    (measurable_cube _ _).inter (measurable_cube _ _)
  have hf (p : X × X) : volume (common L p) ≠ ⊤ :=
    ne_top_of_le_ne_top (cube_finite hL.le p.1) (measure_mono inter_subset_left)
  have hb (p : X × X) : volume.real (common L p) ≤ L ^ 3 := by
    rw [common,volume_inter hL]
    exact mul_le_of_le_one_right (by positivity) (overlap_le hL _)
  have he (z : X) : correction G (cut L z f) =
      ∫ p : X × X, (common L p).indicator (fun _ => (integrand G f.val p).re) z := by
    exact (integral_re (hi (cut L z f))).symm.trans
      (integral_congr_ae (restrict_integrand L z G f))
  have h := sections (g := fun p => (integrand G f.val p).re) (joint_common L) hs hf hb
    (Complex.continuous_re.measurable.comp (CubeKernel.integrand_measurable hG f.val))
    (hi f).re _ he
  simpa only [common,volume_inter hL,mul_assoc,integral_const_mul] using h

end Curvature.FIO.CubeAverage
