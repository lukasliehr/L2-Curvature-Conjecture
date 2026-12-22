import Curvature.Optical.PhaseSlab.Kernels
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The kernel of the section areas

For `st:fm136-1:optical-slab`. The section areas `dA_{t,s,ω}` depend measurably on the time, the
level and the angle together, and they form an s-finite kernel. Integrals of jointly measurable
functions over the sections are therefore measurable, and Tonelli's theorem holds for the faces.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {t s : ℝ} {θ : A}

section Extension

variable [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

/-- Jointly smooth functions are jointly measurable on the slab. -/
theorem joint_measurable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {f : ℝ × M → A → F} (hf : P.JointFunction f) :
    Measurable ((space J M ×ˢ O).indicator (Function.uncurry f)) := by
  classical
  rw [← piecewise_eq_indicator]
  exact (joint_continuousOn hf).measurable_piecewise continuousOn_const
    (((carrier_measurable J).prod .univ).prod P.isOpen.measurableSet)

/-- The factor `b⁻¹`, extended by zero. -/
def rise (z : ℝ × ℝ × A) (x : M) : ℝ≥0∞ :=
  ENNReal.ofReal ((space J M ×ˢ O).indicator (Function.uncurry P.b) ((z.1,x),z.2.2))⁻¹

theorem rise_measurable : Measurable (Function.uncurry (rise P)) :=
  (((joint_measurable P joint_b).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    measurable_fst.snd.snd)).inv).ennreal_ofReal

omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ,G) ∞ A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem rise_mul (ht : t ∈ J.carrier) (hθ : θ ∈ O) (s : ℝ) (x : M) :
    rise P (t,s,θ) x * ENNReal.ofReal (P.b (t,x) θ) = 1 := by
  have hb : 0 < P.b (t,x) θ := P.b_pos (p := (t,x)) ht hθ
  have h : (space J M ×ˢ O).indicator (Function.uncurry P.b) ((t,x),θ) = P.b (t,x) θ :=
    indicator_of_mem (show ((t,x),θ) ∈ space J M ×ˢ O from ⟨⟨ht,mem_univ _⟩,hθ⟩) _
  rw [rise,h,← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),inv_mul_cancel₀ hb.ne',
    ENNReal.ofReal_one]

theorem sectionArea_density (t s : ℝ) (θ : A) :
    sectionArea P t s θ = (levelArea P t s θ).withDensity (rise P (t,s,θ)) := by
  by_cases h : t ∈ J.carrier ∧ θ ∈ O
  · have he : levelArea P t s θ = (regular P h.1 h.2).slice s := dif_pos h
    have hr : Measurable (rise P (t,s,θ)) := (rise_measurable P).of_uncurry_left
    ext B hB
    rw [withDensity_apply _ hB,← lintegral_indicator hB,he,
      (regular P h.1 h.2).lintegral_slice s (hr.indicator hB),← lintegral_indicator_one hB,
      lintegral_sectionArea P h.1 h.2 (measurable_one.indicator hB)]
    refine lintegral_congr fun x => ?_
    rw [regular_lapse P h.1 h.2]
    by_cases hx : x.val ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem hx,rise_mul P h.1 h.2]
      rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  · have he : levelArea P t s θ = 0 := dif_neg h
    rw [sectionArea_outside P h,he]
    simp

variable [MeasurableSpace E] [BorelSpace E]

theorem exists_levelKernel :
    ∃ K : Kernel (ℝ × ℝ × A) M, IsSFiniteKernel K ∧ ∀ z, K z = levelArea P z.1 z.2.1 z.2.2 := by
  refine exists_kernel (fun x φ hφ => levelArea_bump P (chart_mem_maximalAtlas x) hφ) ?_
  rintro x φ hφ ⟨t,s,θ⟩
  by_cases h : t ∈ J.carrier ∧ θ ∈ O
  · have he : levelArea P t s θ = (regular P h.1 h.2).slice s := dif_pos h
    change ∫⁻ p, lift (chartAt E x) φ p ∂levelArea P t s θ < ⊤
    rw [he]
    exact (level_continuous (regular P h.1 h.2) (by simpa using hφ)).2 s
  · have he : levelArea P t s θ = 0 := dif_neg h
    change ∫⁻ p, lift (chartAt E x) φ p ∂levelArea P t s θ < ⊤
    rw [he,lintegral_zero_measure]
    exact ENNReal.zero_lt_top

theorem exists_sectionKernel :
    ∃ K : Kernel (ℝ × ℝ × A) M, IsSFiniteKernel K ∧ ∀ z, K z = sectionArea P z.1 z.2.1 z.2.2 := by
  obtain ⟨K,h,hK⟩ := exists_levelKernel P
  refine ⟨K.withDensity (rise P),
    Kernel.IsSFiniteKernel.withDensity K fun _ _ => ENNReal.ofReal_ne_top,fun z => ?_⟩
  rw [Kernel.withDensity_apply _ (rise_measurable P),hK]
  exact (sectionArea_density P z.1 z.2.1 z.2.2).symm

/-- The section areas as a kernel of the time, the level and the angle. -/
def sectionKernel : Kernel (ℝ × ℝ × A) M :=
  ⟨fun z => sectionArea P z.1 z.2.1 z.2.2,by
    obtain ⟨K,-,hK⟩ := exists_sectionKernel P
    exact (funext hK : (fun z => K z) = _) ▸ K.measurable⟩

@[simp] theorem sectionKernel_apply (z : ℝ × ℝ × A) :
    sectionKernel P z = sectionArea P z.1 z.2.1 z.2.2 := rfl

instance : IsSFiniteKernel (sectionKernel P) := by
  obtain ⟨K,h,hK⟩ := exists_sectionKernel P
  have he : sectionKernel P = K := Kernel.ext fun z => (hK z).symm
  exact he ▸ h

/-- Integrals over the sections are jointly measurable in all parameters. -/
theorem measurable_section_integral {Z : Type*} [MeasurableSpace Z] {f : Z × ℝ × M → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun z : Z × ℝ × ℝ × A =>
      ∫⁻ x, f (z.1,z.2.1,x) ∂sectionArea P z.2.1 z.2.2.1 z.2.2.2 := by
  have h : Measurable fun w : (Z × ℝ × ℝ × A) × M => f (w.1.1,w.1.2.1,w.2) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  exact Measurable.lintegral_kernel_prod_right' (κ := (sectionKernel P).comap
    (fun z : Z × ℝ × ℝ × A => z.2) measurable_snd) h

end Extension

end Curvature.Optical.PhaseSlab
