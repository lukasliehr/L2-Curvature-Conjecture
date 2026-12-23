import Curvature.Optical.Lapse.Trace.Array
import Curvature.Optical.Section.Critical.Length
import Curvature.Optical.ShortNull.Sobolev.Differential
import Curvature.Sharp.ClassicalWeak
import Curvature.Sobolev.Three
import Mathlib.Analysis.RCLike.Lemmas

/-!
# The homogeneous fourth norm on the sections of a slice

Lemma `st:short-null:L4`. The first inequality is the transverse power estimate at the exponents
4, 6 and 2. A leaf chart supplies its hypotheses with the constant of the chart: Lebesgue
measure is at most `C^{3/2}` times the slice volume, the section area at most `C` times the
planar measure, and the transverse coordinate velocity has length at most `C^{1/2}`. The second
inequality is the homogeneous Sobolev estimate in the chart, which needs no second norm of the
function.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.LeafChart
open Heat.Plane (X)
open CoordinateDensity (differentialLength)
open Section.Critical (arrayRate arrayRate_direction)
open Sobolev (classicalGradient S₃)

variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [IsManifold J ∞ N]
    {g : BilinearField J N} {w : N → ℝ} {C : ℝ} (Φ : LeafChart J g w C)

/-- The transverse coordinate velocity has squared length at most the chart constant. -/
theorem axis_velocity (s : ℝ) (y : X) :
    g (Φ.map (s,y)) (mfderiv 𝓘(ℝ,ℝ × X) J Φ.map (s,y) ((1,0) : ℝ × X))
      (mfderiv 𝓘(ℝ,ℝ × X) J Φ.map (s,y) ((1,0) : ℝ × X)) ≤ C := by
  refine (Φ.bounds (s,y) (1,0)).2.trans_eq ?_
  simp

/-- The derivative of a function along a transverse coordinate line. -/
theorem axis_rate {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : N → F}
    (hf : ContMDiff J 𝓘(ℝ,F) 1 f) (s : ℝ) (y : X) :
    ‖deriv (fun t => f (Φ.map (t,y))) s‖ ≤ √C * arrayRate Φ.riemannian f (Φ.map (s,y)) := by
  have hF : ContDiff ℝ 1 (f ∘ Φ.map) :=
    (hf.comp (Φ.map.contMDiff.of_le (by simp))).contDiff
  have hl : HasDerivAt (fun t : ℝ => (t,y)) ((1:ℝ),(0:X)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have h₁ := ((hF.differentiable one_ne_zero (s,y)).hasFDerivAt.comp_hasDerivAt s hl).deriv
  have h₂ := mfderiv_comp_apply (s,y) (hf.mdifferentiable one_ne_zero (Φ.map (s,y)))
    (Φ.map.mdifferentiable (by simp) (s,y)) ((1,0) : ℝ × X)
  rw [mfderiv_eq_fderiv] at h₂
  have hd : deriv (fun t => f (Φ.map (t,y))) s = mvfderiv J f (Φ.map (s,y))
      (mfderiv 𝓘(ℝ,ℝ × X) J Φ.map (s,y) ((1,0) : ℝ × X)) := h₁.trans h₂
  rw [hd]
  refine (arrayRate_direction Φ.riemannian _).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Φ.axis_velocity s y)) (Real.sqrt_nonneg _)

variable [MeasurableSpace N] [BorelSpace N]

/-- The section area is at most the chart constant times the planar measure. -/
theorem area_push (v : ℝ) : (Φ.chart v).area ≤
    ENNReal.ofReal C • (volume : Measure X).map fun y => Φ.map (v,y) := by
  refine (Measure.map_mono (area_le (Φ.chart v).plane) (Φ.chart v).measurable_map).trans_eq ?_
  rw [Measure.map_smul]
  rfl

variable [SecondCountableTopology N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 3)))

/-- Lebesgue measure in the chart is at most `C^{3/2}` times the slice volume. -/
theorem volume_push : ((volume : Measure ℝ).prod (volume : Measure X)).map Φ.map ≤
    ENNReal.ofReal (C ^ (3/2:ℝ)) • Φ.riemannian.volumeMeasure b := by
  have hs := (CoordinateDensity.pullback_riemannian Φ.riemannian Φ.cartesian).toSmoothMetric.symm
  have hv := CoordinateDensity.volume_le (h := CoordinateDensity.pullback g Φ.cartesian) hs
    Φ.one_le Φ.comparable
  have he : (Φ.map : ℝ × X → N) = Φ.cartesian ∘ prependTime 2 :=
    funext fun z => (Φ.cartesian_apply z).symm
  have hc : Measurable Φ.cartesian := Φ.cartesian.continuous.measurable
  rw [he,← Measure.map_map hc (prependTime 2).continuous.measurable,
    (measurePreserving_prependTime 2).map_eq]
  refine (Measure.map_mono hv hc).trans_eq ?_
  rw [Measure.map_smul,(CoordinateDensity.measurePreserving Φ.riemannian Φ.cartesian b).map_eq]
  norm_num

variable {𝕂 : Type*} [RCLike 𝕂] {f : N → 𝕂}

omit [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
/-- The two lengths of the differential of a scalar function agree. -/
theorem arrayRate_scalar (hg : IsRiemannian J g) (f : N → 𝕂) (p : N) :
    arrayRate hg f p = differentialLength g f p := by
  obtain ⟨B,hB⟩ := hg.exists_ortho p
  rw [CoordinateDensity.differentialLength_frame hg hB]
  exact Section.Critical.arrayRate_frame hg hB

/-- The transverse power estimate at the exponents 4, 6 and 2. -/
theorem four_le (hf : ContMDiff J 𝓘(ℝ,𝕂) 1 f)
    (h₆ : eLpNorm f 6 (Φ.riemannian.volumeMeasure b) < ⊤) (v : ℝ) :
    eLpNorm f 4 (Φ.chart v).area ^ 4 ≤ ENNReal.ofReal (4 * C ^ 3) *
      eLpNorm f 6 (Φ.riemannian.volumeMeasure b) ^ 3 *
        eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) := by
  have hC : 0 < C := zero_lt_one.trans_le Φ.one_le
  have hc : Continuous (Φ.map : ℝ × X → N) := Φ.map.continuous
  have hF : ContDiff ℝ 1 (f ∘ Φ.cartesian) :=
    (hf.comp (Φ.cartesian.contMDiff.of_le (by simp))).contDiff
  have hD : AEMeasurable (differentialLength g f) (Φ.riemannian.volumeMeasure b) :=
    (CoordinateDensity.differentialLength_continuous Φ.riemannian Φ.cartesian
      hf).measurable.aemeasurable
  have key := Lapse.array_trace (μ := Φ.riemannian.volumeMeasure b) (ν := (volume : Measure X))
    (Φ := Φ.map) (σ := fun t => (Φ.chart t).area) (u := f) (D := differentialLength g f)
    (K := C) (m := 4) (q := 2) (p := 2) hc.measurable Φ.one_le (Φ.volume_push b)
    Φ.area_push Real.HolderConjugate.two_two (by norm_num) hf.continuous.norm.measurable
    (by norm_num; exact h₆) hD
    (fun y => (hf.comp ((Φ.map.contMDiff.of_le (by simp)).comp
      (contDiff_id.prodMk contDiff_const).contMDiff)).contDiff)
    (fun s y => by
      refine (Φ.axis_rate hf s y).trans_eq ?_
      rw [arrayRate_scalar]) v
  have he : eLpNorm f 4 (Φ.chart v).area ^ 4 =
      ∫⁻ x, ‖f x‖ₑ ^ (4:ℝ) ∂(Φ.chart v).area := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp),ENNReal.toReal_ofNat,
      ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [he]
  refine key.trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_pow hC.le]
  norm_num

/-- The homogeneous Sobolev inequality on the slice. -/
theorem six_le (hf : ContMDiff J 𝓘(ℝ,𝕂) 1 f)
    (h₆ : eLpNorm f 6 (Φ.riemannian.volumeMeasure b) < ⊤)
    (hd : eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) < ⊤) :
    eLpNorm f 6 (Φ.riemannian.volumeMeasure b) ≤ ENNReal.ofReal (S₃ * C ^ (3/2:ℝ)) *
      eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) := by
  have hC : 0 < C := zero_lt_one.trans_le Φ.one_le
  have hG : ContDiff ℝ 1 (f ∘ Φ.cartesian) :=
    (hf.comp (Φ.cartesian.contMDiff.of_le (by simp))).contDiff
  have h₀ : MemLp (f ∘ Φ.cartesian) 6 volume := ⟨hG.continuous.aestronglyMeasurable,
    (CoordinateDensity.eLpNorm_comp_le Φ.riemannian Φ.cartesian b Φ.one_le Φ.comparable f
      6).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₆)⟩
  have h₁ : eLpNorm (classicalGradient (f ∘ Φ.cartesian)) 2 volume ≤
      ENNReal.ofReal (C ^ (5/4:ℝ)) *
        eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) := by
    refine (CoordinateDensity.gradient_eLpNorm_le Φ.riemannian Φ.cartesian b Φ.one_le
      Φ.comparable (hf.mdifferentiable one_ne_zero) 2).trans_eq ?_
    norm_num
  have hw : Sobolev.HasWeakGradient ⊤ (f ∘ Φ.cartesian) (classicalGradient (f ∘ Φ.cartesian)) :=
    ⟨hG.continuous.locallyIntegrable.locallyIntegrableOn _,
      fun j => Sharp.classical_weak (Ω := ⊤) hG.contDiffOn j⟩
  have hs := (Sobolev.sobolev_three hw
    ⟨(Sobolev.classicalGradient_continuous hG).aestronglyMeasurable,
      h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd)⟩ (.inl h₀)).2
  refine ((CoordinateDensity.eLpNorm_le Φ.riemannian Φ.cartesian b Φ.one_le Φ.comparable f
    6).trans (mul_le_mul_right (hs.trans (mul_le_mul_right h₁ _)) _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by have := Sobolev.S₃_pos; positivity),ENNReal.toReal_ofNat]
  congr 2
  have h : C ^ (((3:ℕ):ℝ) / (2*6)) * C ^ (5/4:ℝ) = C ^ (3/2:ℝ) := by
    rw [← Real.rpow_add hC]
    norm_num
  rw [← h]
  ring

/-- Lemma `st:short-null:L4`. Both inequalities with the supremum over all levels. -/
theorem section_four (hf : ContMDiff J 𝓘(ℝ,𝕂) 1 f)
    (h₆ : MemLp f 6 (Φ.riemannian.volumeMeasure b))
    (hd : MemLp (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b)) :
    (⨆ v : ℝ, eLpNorm f 4 (Φ.chart v).area ^ 4) ≤ ENNReal.ofReal (4 * C ^ 3) *
        eLpNorm f 6 (Φ.riemannian.volumeMeasure b) ^ 3 *
          eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) ∧
      ENNReal.ofReal (4 * C ^ 3) * eLpNorm f 6 (Φ.riemannian.volumeMeasure b) ^ 3 *
          eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) ≤
        ENNReal.ofReal (4 * C ^ (15/2:ℝ) * S₃^3) *
          eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) ^ 4 := by
  refine ⟨iSup_le fun v => Φ.four_le b hf h₆.2 v,?_⟩
  have hC : 0 < C := zero_lt_one.trans_le Φ.one_le
  have hS := Sobolev.S₃_pos
  set A := eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b)
  calc
    _ ≤ ENNReal.ofReal (4 * C ^ 3) * (ENNReal.ofReal (S₃ * C ^ (3/2:ℝ)) * A) ^ 3 * A := by
      gcongr
      exact Φ.six_le b hf h₆.2 hd.2
    _ = _ := by
      have h : C ^ (15/2:ℝ) = C ^ 3 * (C ^ (3/2:ℝ))^3 := by
        rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hC.le,← Real.rpow_add hC]
        norm_num
      rw [mul_pow,← ENNReal.ofReal_pow (by positivity),← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),h,mul_assoc,← pow_succ]
      congr 2
      ring

end Curvature.Optical.ShortNull.LeafChart
