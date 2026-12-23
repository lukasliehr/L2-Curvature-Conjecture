import Curvature.Fourier.Background.Minkowski
import Curvature.Optical.Buffer.ArcProjection
import Curvature.Optical.Buffer.FaceSuprema

/-!
# Faces for a general time measure

For `st:a19-optical-buffer:freezing`. The measure `dλ(t) dA_{t,v,ϑ}` is defined for every s-finite
measure λ on the time axis. For `dλ = dt` on `[0,S]` it is the face measure, and for a point mass at
`t_*` it is the area of the section at `t_*`. The projection to a level along planar labels and
Minkowski's inequality are proved for all these measures together.
-/

open Filter MeasureTheory Module Set Manifold ProbabilityTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open Metric (closedBall)
open NormalizedPhase (AngularBasis)
open PhaseSlab (sectionArea sectionKernel face)

section SlabMap

variable {S : ℝ}

/-- The projection of `ℝ × ℝ³` to the slab, the identity on the slab. -/
def slabMap (S : ℝ) (p : ℝ × Space) : ℝ × Space := (max 0 (min p.1 S),p.2)

theorem slabMap_continuous : Continuous (slabMap S) := by
  unfold slabMap
  fun_prop

theorem slabMap_mem (hS : 0 ≤ S) (p : ℝ × Space) : slabMap S p ∈ Icc 0 S ×ˢ (univ : Set Space) :=
  ⟨⟨le_max_left _ _,max_le hS (min_le_right _ _)⟩,mem_univ _⟩

theorem slabMap_eq {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) : slabMap S p = p := by
  rw [slabMap,min_eq_left hp.2,max_eq_right hp.1]

theorem slabMap_comp {X : Type*} [TopologicalSpace X] {f : ℝ × Space → X} (hS : 0 ≤ S)
    (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) : Continuous fun p => f (slabMap S p) :=
  hf.comp_continuous slabMap_continuous (slabMap_mem hS)

theorem slabMap_measurable {X : Type*} [MeasurableSpace X] {f : ℝ × Space → X} (hS : 0 ≤ S)
    (hf : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict f)) :
    Measurable fun p => f (slabMap S p) :=
  hf.comp (slabMap_continuous.measurable.subtype_mk (h := slabMap_mem hS))

end SlabMap

/-- Minkowski's inequality for the `L²` norm of an integral. -/
theorem norm_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {ν : Measure ℝ} [SFinite ν] {H : X × ℝ → ℝ≥0∞} (hH : Measurable H) :
    eLpNorm (fun p => ∫⁻ s, H (p,s) ∂ν) 2 μ ≤ ∫⁻ s, eLpNorm (fun p => H (p,s)) 2 μ ∂ν := by
  have h1 (f : X → ℝ≥0∞) : eLpNorm f 2 μ = (∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    rfl
  simp only [h1]
  exact Fourier.lintegral_minkowski one_le_two hH.aemeasurable

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) (m : Measure ℝ)

/-- The measure `dλ(t) dA_{t,v,ϑ}` on `ℝ × ℝ³`. -/
def timeFace (v : ℝ) (θ : Sphere) : Measure (ℝ × Space) :=
  m ⊗ₘ (sectionKernel B.phase).comap (fun t => (t,v,θ))
    (measurable_id.prodMk measurable_const)

variable {B m} {v : ℝ} {θ : Sphere} {f : ℝ × Space → ℝ≥0∞}

theorem lintegral_timeFace [SFinite m] (hf : Measurable f) : ∫⁻ p, f p ∂B.timeFace m v θ =
    ∫⁻ t, ∫⁻ x, f (t,x) ∂sectionArea B.phase t v θ ∂m := Measure.lintegral_compProd hf

/-- For the time measure `dt` on `[0,S]` this is the face measure. -/
theorem timeFace_volume : B.timeFace (volume.restrict (Icc 0 S)) v θ = face B.phase v θ :=
  Measure.ext_of_lintegral _ fun _ hf =>
    (lintegral_timeFace hf).trans (PhaseSlab.lintegral_face B.phase hf v θ).symm

/-- For a unit point mass it is the area of the section at that time. -/
theorem timeFace_dirac (t : ℝ) : B.timeFace (Measure.dirac t) v θ =
    (sectionArea B.phase t v θ).map (Prod.mk t) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_timeFace hf,lintegral_map hf measurable_prodMk_left,lintegral_dirac']
  exact Measurable.lintegral_kernel_prod_right' (κ := (sectionKernel B.phase).comap
    (fun t => (t,v,θ)) (measurable_id.prodMk measurable_const)) hf

variable [SFinite m] (hm : ∀ᵐ t ∂m, t ∈ Icc 0 S)
include hm

theorem timeFace_ae : ∀ᵐ p ∂B.timeFace m v θ, p.1 ∈ Icc 0 S ∧ B.u (p.1,p.2,θ) = v := by
  have hs : MeasurableSet (PhaseSlab.sheet B.phase v θ) :=
    PhaseSlab.sheet_measurable B.phase (mem_univ θ) v
  have h1 : B.timeFace m v θ (PhaseSlab.sheet B.phase v θ)ᶜ = 0 := by
    rw [← lintegral_indicator_one hs.compl,lintegral_timeFace (measurable_one.indicator hs.compl)]
    refine (lintegral_congr_ae (hm.mono fun t ht => ?_)).trans lintegral_zero
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have h2 : ∀ᵐ x ∂sectionArea B.phase t v θ, x ∈ PhaseSlab.cut B.phase t v θ :=
      ae_iff.mpr (PhaseSlab.sectionArea_compl B.phase t v θ)
    filter_upwards [h2] with x hx
    exact indicator_of_notMem (not_not.mpr (show (t,x) ∈ PhaseSlab.sheet B.phase v θ from
      ⟨ht,hx⟩)) _
  exact (ae_iff.mpr h1 : ∀ᵐ p ∂B.timeFace m v θ, p ∈ PhaseSlab.sheet B.phase v θ).mono
    fun p hp => ⟨hp.1,hp.2⟩

/-- The measures are sigma-finite if the time measure is finite. -/
theorem timeFace_sigmaFinite [IsFiniteMeasure m] (hB : B.Charts A) (v : ℝ) (θ : Sphere) :
    SigmaFinite (B.timeFace m v θ) := by
  let f : Face := ⟨v,θ,PhaseSlab.planeBasis θ⟩
  have hb (n : ℕ) : B.timeFace m v θ {q | ‖q.2‖ ≤ n} < ⊤ := by
    have h1 : MeasurableSet {q : ℝ × Space | ‖q.2‖ ≤ n} :=
      measurableSet_le measurable_snd.norm measurable_const
    rw [← lintegral_indicator_one h1,lintegral_timeFace (measurable_one.indicator h1)]
    refine lt_of_le_of_lt (b := ∫⁻ _, ENNReal.ofReal (4 * A^4 * Λ * (n:ℝ)^2) ∂m) ?_ ?_
    · refine lintegral_mono_ae (hm.mono fun t ht => ?_)
      have h2 : MeasurableSet {x : Space | ‖x‖ ≤ n} :=
        measurableSet_le measurable_norm measurable_const
      refine le_trans (le_of_eq ?_) (f.area_ball hB ht (Nat.cast_nonneg n))
      rw [← lintegral_indicator_one h2]
      rfl
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top m _)
  exact ⟨⟨{ set := fun n => {q | ‖q.2‖ ≤ n}
            set_mem := fun _ => mem_univ _
            finite := hb
            spanning := eq_univ_of_forall fun q => mem_iUnion.mpr (exists_nat_ge ‖q.2‖) }⟩⟩

/-- The projection to a level of `u_ϑ` along the planar labels multiplies `L²` norms by at most
`√2A²`, for every time measure on the slab. -/
theorem levelPoint_norm (hB : B.Charts A) (a : AngularBasis θ) {α : Sphere}
    (hd : ‖(θ:Space) - α‖ ≤ (64*A^9)⁻¹) (v s : ℝ) {g : ℝ × Space → ℝ≥0∞} (hg : Measurable g) :
    eLpNorm (fun p => g ((slabMap S p).1,B.levelPoint a s (slabMap S p))) 2 (B.timeFace m v α) ≤
      ENNReal.ofReal (√2*A^2) * eLpNorm g 2 (B.timeFace m s θ) := by
  have hc : Continuous fun p => B.levelPoint a s (slabMap S p) :=
    slabMap_comp B.pos.le ((hB.levelPoint_continuousOn a).comp
      (f := fun p : ℝ × Space => (s,p)) (by fun_prop) fun p hp => ⟨mem_univ _,hp⟩)
  have h1 : Measurable fun p => g ((slabMap S p).1,B.levelPoint a s (slabMap S p)) :=
    hg.comp (slabMap_continuous.fst.measurable.prodMk hc.measurable)
  have h2 (μ : Measure (ℝ × Space)) (f : ℝ × Space → ℝ≥0∞) :
      eLpNorm f 2 μ = (∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    rfl
  have h3 : ∫⁻ p, g ((slabMap S p).1,B.levelPoint a s (slabMap S p)) ^ (2:ℝ) ∂B.timeFace m v α ≤
      ENNReal.ofReal (2*A^4) * ∫⁻ p, g p ^ (2:ℝ) ∂B.timeFace m s θ := by
    rw [lintegral_timeFace (h1.pow_const _),lintegral_timeFace (hg.pow_const _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hm.mono fun t ht => ?_)
    have h4 := hB.levelPoint_lintegral a ht hd v s
      ((hg.comp measurable_prodMk_left).pow_const (2:ℝ) : Measurable fun x => g (t,x) ^ (2:ℝ))
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h4
    rw [slabMap_eq (p := (t,x)) ht]
    rfl
  rw [h2,h2]
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg
    (by positivity) (by norm_num)]
  congr 2
  rw [← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num),show A^4 = (A^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg A)]

end BufferSlab
end Curvature.Optical.Buffer
