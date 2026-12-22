import Curvature.TransportCap.Section

/-!
# Faces of a regular function on a slab

The face measure `dt dA_t` of Definition `st:fm139-1:cap-data`. The section areas form an s-finite
kernel of the time and the level, as limits of the volumes between two levels. Tonelli's theorem
gives the face integrals, and the coarea formula on every slice gives `dV = ds (n b dt dA_t)`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] {D : NormalSlab J E M} {v : ℝ × M → ℝ} {t s : ℝ}

variable {χ : OpenPartialHomeomorph M E} {φ : E → ℝ}

/-- The parameters and the coordinates of the points of the slab. -/
def params (J : Time.Domain) (χ : OpenPartialHomeomorph M E) : Set ((ℝ × ℝ) × E) :=
  {z | z.1.1 ∈ J.carrier ∧ z.2 ∈ χ.target}

/-- The part between two levels in a chart. -/
def band (J : Time.Domain) (v : ℝ × M → ℝ) (χ : OpenPartialHomeomorph M E) (n : ℕ) :
    Set ((ℝ × ℝ) × E) :=
  params J χ ∩ (fun z => (z.1.2,v (z.1.1,χ.symm z.2))) ⁻¹'
    {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < q.1 + 1/((n:ℝ)+1)}

theorem band_integral (h : Regular D v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (ht : t ∈ J.carrier) (hφ : Continuous φ) (n : ℕ) :
    ∫⁻ y, (band J v χ n).indicator (fun z => slab D χ φ (z.1.1,z.2)) ((t,s),y) =
      ∫⁻ x, ((fun x => v (t,x)) ⁻¹' Ioo s (s + 1/((n:ℝ)+1))).indicator (lift χ φ) x
        ∂sliceVolume D t := by
  have hB : MeasurableSet ((fun x => v (t,x)) ⁻¹' Ioo s (s + 1/((n:ℝ)+1))) :=
    (PositivePhase.slice_smooth h.smooth ht).continuous.measurable measurableSet_Ioo
  rw [slice_part D hχ ht hφ hB]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ χ.target ∩ χ.symm ⁻¹' ((fun x => v (t,x)) ⁻¹' Ioo s (s + 1/((n:ℝ)+1)))
  · rw [indicator_of_mem hy,indicator_of_mem (show ((t,s),y) ∈ band J v χ n from
      ⟨⟨ht,hy.1⟩,hy.2⟩)]
  · rw [indicator_of_notMem hy,indicator_of_notMem fun h : ((t,s),y) ∈ band J v χ n =>
      hy ⟨h.1.2,h.2⟩]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem params_measurable : MeasurableSet (params (M := M) J χ) :=
  (measurable_fst.fst (carrier_measurable J)).inter (measurable_snd χ.open_target.measurableSet)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem band_measurable (h : Regular D v) (n : ℕ) : MeasurableSet (band J v χ n) := by
  have hc : ContinuousOn (fun z : (ℝ × ℝ) × E => (z.1.2,v (z.1.1,χ.symm z.2))) (params J χ) := by
    refine continuous_fst.snd.continuousOn.prodMk ?_
    have h1 : ContinuousOn (fun z : (ℝ × ℝ) × E => (z.1.1,χ.symm z.2)) (params J χ) :=
      continuous_fst.fst.continuousOn.prodMk (χ.continuousOn_symm.comp
        continuous_snd.continuousOn fun z hz => hz.2)
    exact (smooth_continuousOn h.smooth).comp h1 fun z hz => ⟨hz.1,mem_univ _⟩
  refine measurableSet_on hc params_measurable ?_
  exact ((isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))).measurableSet

theorem weightedArea_bump (h : Regular D v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hφ : Bump χ.target φ) :
    Measurable fun z : ℝ × ℝ => ∫⁻ x, lift χ φ x ∂weightedArea D v z.1 z.2 := by
  let F (n : ℕ) (z : ℝ × ℝ) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞) *
    ∫⁻ y, (band J v χ n).indicator (fun z => slab D χ φ (z.1.1,z.2)) (z,y)
  have hc (n : ℕ) : ContinuousOn (fun z : (ℝ × ℝ) × E => slab D χ φ (z.1.1,z.2))
      (band J v χ n) := (slab_continuousOn D hχ hφ.continuous).comp
    (continuous_fst.fst.prodMk continuous_snd).continuousOn fun z hz => ⟨hz.1.1,hz.1.2⟩
  have hF (n) : Measurable (F n) := (Optical.PhaseSlab.measurable_section
    (measurable_extension (band_measurable h n) (hc n)) fun _ => rfl).const_mul _
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr ?_)
  rintro ⟨t,s⟩
  by_cases ht : t ∈ J.carrier
  · have hl := level_limit (stdOrthonormalBasis ℝ E) (h.level ht) hφ s
    rw [← sliceVolume_eq D _ ht] at hl
    have he : weightedArea D v t s = (h.level ht).slice s := dif_pos ⟨ht,h⟩
    simp only [he,F,band_integral h hχ ht hφ.continuous]
    exact hl
  · have he : weightedArea D v t s = 0 := dif_neg fun h => ht h.1
    have h0 (n y) : (band J v χ n).indicator (fun z => slab D χ φ (z.1.1,z.2)) ((t,s),y) = 0 :=
      indicator_of_notMem (fun hz => ht hz.1.1) _
    simp only [he,F,h0,lintegral_zero,mul_zero,lintegral_zero_measure]
    exact tendsto_const_nhds

/-- The factor `b⁻¹`, extended by zero. -/
def rise (D : NormalSlab J E M) (v : ℝ × M → ℝ) (z : ℝ × ℝ) (x : M) : ℝ≥0∞ :=
  ENNReal.ofReal ((space J M).indicator (lapse D v) (z.1,x))⁻¹

omit [MeasurableSpace E] [BorelSpace E] in
theorem lapse_measurable (h : Regular D v) :
    Measurable ((space J M).indicator (lapse D v)) := by
  classical
  rw [← piecewise_eq_indicator]
  exact h.lapse_continuous.measurable_piecewise continuousOn_const space_measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem rise_measurable (h : Regular D v) : Measurable (Function.uncurry (rise D v)) :=
  (((lapse_measurable h).comp (measurable_fst.fst.prodMk measurable_snd)).inv).ennreal_ofReal

omit [MeasurableSpace E] [BorelSpace E] in
theorem area_density (h : Regular D v) (t s : ℝ) :
    area D v t s = (weightedArea D v t s).withDensity (rise D v (t,s)) := by
  by_cases ht : t ∈ J.carrier
  · have he : weightedArea D v t s = (h.level ht).slice s := dif_pos ⟨ht,h⟩
    have hr : Measurable (rise D v (t,s)) := (rise_measurable h).of_uncurry_left
    ext B hB
    rw [withDensity_apply _ hB,← lintegral_indicator hB,he,
      (h.level ht).lintegral_slice s (hr.indicator hB),← lintegral_indicator_one hB,
      lintegral_area h ht (measurable_one.indicator hB)]
    refine lintegral_congr fun x => ?_
    have hb : 0 < lapse D v (t,x.val) := h.lapse_pos (p := (t,x.val)) ht
    have hi : (space J M).indicator (lapse D v) (t,x.val) = lapse D v (t,x.val) :=
      indicator_of_mem (show (t,x.val) ∈ space J M from ⟨ht,mem_univ _⟩) _
    rw [h.level_lapse ht]
    by_cases hx : x.val ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem hx,rise,hi,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),inv_mul_cancel₀ hb.ne',ENNReal.ofReal_one]
      rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  · have he : weightedArea D v t s = 0 := dif_neg fun h => ht h.1
    rw [area_outside ht,he]
    simp

theorem exists_areaKernel (h : Regular D v) :
    ∃ K : Kernel (ℝ × ℝ) M, IsSFiniteKernel K ∧ ∀ z, K z = area D v z.1 z.2 := by
  obtain ⟨K,hs,hK⟩ : ∃ K : Kernel (ℝ × ℝ) M, IsSFiniteKernel K ∧
      ∀ z, K z = weightedArea D v z.1 z.2 := by
    refine exists_kernel (fun x φ hφ => weightedArea_bump h (chart_mem_maximalAtlas x) hφ) ?_
    rintro x φ hφ ⟨t,s⟩
    by_cases ht : t ∈ J.carrier
    · have he : weightedArea D v t s = (h.level ht).slice s := dif_pos ⟨ht,h⟩
      change ∫⁻ p, lift (chartAt E x) φ p ∂weightedArea D v t s < ⊤
      rw [he]
      exact (level_continuous (h.level ht) (by simpa using hφ)).2 s
    · have he : weightedArea D v t s = 0 := dif_neg fun h => ht h.1
      change ∫⁻ p, lift (chartAt E x) φ p ∂weightedArea D v t s < ⊤
      rw [he,lintegral_zero_measure]
      exact ENNReal.zero_lt_top
  refine ⟨K.withDensity (rise D v),
    Kernel.IsSFiniteKernel.withDensity K fun _ _ => ENNReal.ofReal_ne_top,fun z => ?_⟩
  rw [Kernel.withDensity_apply _ (rise_measurable h),hK]
  exact (area_density h z.1 z.2).symm

open Classical in
/-- The section areas as a kernel of the time and the level. -/
def areaKernel (D : NormalSlab J E M) (v : ℝ × M → ℝ) : Kernel (ℝ × ℝ) M :=
  if h : Regular D v then (exists_areaKernel h).choose else 0

theorem areaKernel_apply (h : Regular D v) (z : ℝ × ℝ) :
    areaKernel D v z = area D v z.1 z.2 := by
  rw [areaKernel,dif_pos h]
  exact (exists_areaKernel h).choose_spec.2 z

instance : IsSFiniteKernel (areaKernel D v) := by
  by_cases h : Regular D v
  · rw [areaKernel,dif_pos h]
    exact (exists_areaKernel h).choose_spec.1
  · rw [areaKernel,dif_neg h]
    infer_instance

/-- The face measures as a kernel of the level. -/
def faceKernel (D : NormalSlab J E M) (v : ℝ × M → ℝ) : Kernel ℝ (ℝ × M) :=
  Kernel.const _ (volume.restrict J.carrier) ⊗ₖ (areaKernel D v).comap
    (fun z : ℝ × ℝ => (z.2,z.1)) measurable_swap

instance : IsSFiniteKernel (faceKernel D v) := by
  unfold faceKernel
  infer_instance

/-- The measure `dt dA_t` on the face `{v = s}` of the slab. -/
def face (D : NormalSlab J E M) (v : ℝ × M → ℝ) (s : ℝ) : Measure (ℝ × M) := faceKernel D v s

variable {f : ℝ × M → ℝ≥0∞}

/-- Tonelli's formula for the face measure. -/
theorem lintegral_face (h : Regular D v) (hf : Measurable f) (s : ℝ) :
    ∫⁻ p, f p ∂face D v s = ∫⁻ t in J.carrier, ∫⁻ x, f (t,x) ∂area D v t s := by
  refine (Kernel.lintegral_compProd _ _ _ hf).trans ?_
  refine lintegral_congr fun t => ?_
  rw [Kernel.comap_apply,areaKernel_apply h]

omit [MeasurableSpace E] [BorelSpace E] in
theorem face_measurable (h : Regular D v) :
    MeasurableSet {p : ℝ × M | p.1 ∈ J.carrier ∧ v p = s} := by
  have h₁ := measurableSet_on (smooth_continuousOn h.smooth) space_measurable
    (measurableSet_singleton s)
  convert h₁ using 1
  exact Set.ext fun p => ⟨fun hp => ⟨⟨hp.1,mem_univ _⟩,hp.2⟩,fun hp => ⟨hp.1.1,hp.2⟩⟩

/-- The face measure is carried by the face. -/
theorem face_ae (h : Regular D v) (s : ℝ) : ∀ᵐ p ∂face D v s, p.1 ∈ J.carrier ∧ v p = s := by
  have hm := (face_measurable (s := s) h).compl
  rw [ae_iff]
  change face D v s {p : ℝ × M | p.1 ∈ J.carrier ∧ v p = s}ᶜ = 0
  rw [← lintegral_indicator_one hm,lintegral_face h (measurable_one.indicator hm)]
  refine (setLIntegral_congr_fun (g := fun _ => 0) (carrier_measurable J) fun t ht => ?_).trans
    lintegral_zero
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr (area_compl h t s)) fun x hx => ?_
  exact indicator_of_notMem (not_not.mpr
    (show (t,x) ∈ {p : ℝ × M | p.1 ∈ J.carrier ∧ v p = s} from ⟨ht,not_not.mp hx⟩)) _

/-- The coarea formula `dV = ds (n b dt dA_t)` on the slab. -/
theorem coarea_face (h : Regular D v) (hf : Measurable f) :
    ∫⁻ p, f p ∂slabVolume D =
      ∫⁻ s, ∫⁻ p, f p * ENNReal.ofReal (D.n p * lapse D v p) ∂face D v s := by
  let bE (p : ℝ × M) : ℝ≥0∞ := ENNReal.ofReal ((space J M).indicator (lapse D v) p)
  have hbE : Measurable bE := (lapse_measurable h).ennreal_ofReal
  let g (p : ℝ × M) : ℝ≥0∞ := lapseExt D p * f p * bE p
  have hg : Measurable g := ((lapseExt_measurable D).mul hf).mul hbE
  have hr (s : ℝ) : ∫⁻ p, f p * ENNReal.ofReal (D.n p * lapse D v p) ∂face D v s =
      ∫⁻ p, g p ∂face D v s := by
    refine lintegral_congr_ae ?_
    filter_upwards [face_ae h s] with p hp
    have hp' : p ∈ space J M := ⟨hp.1,mem_univ _⟩
    have h₁ : lapseExt D p = ENNReal.ofReal (D.n p) :=
      congrArg ENNReal.ofReal (indicator_of_mem hp' _)
    have h₂ : bE p = ENNReal.ofReal (lapse D v p) :=
      congrArg ENNReal.ofReal (indicator_of_mem hp' _)
    simp only [g]
    rw [h₁,h₂,ENNReal.ofReal_mul (D.positive p.1 hp.1 p.2).le]
    ring
  have hm : Measurable fun z : ℝ × ℝ => ∫⁻ x, g (z.1,x) ∂area D v z.1 z.2 := by
    have h₁ : Measurable fun w : (ℝ × ℝ) × M => g (w.1.1,w.2) :=
      hg.comp (measurable_fst.fst.prodMk measurable_snd)
    have h₂ := Measurable.lintegral_kernel_prod_right' (κ := areaKernel D v) h₁
    simpa only [areaKernel_apply h] using h₂
  simp only [hr,lintegral_face h hg]
  rw [lintegral_slabVolume_flat D hf,lintegral_flatVolume D (f := fun p => lapseExt D p * f p)
    ((lapseExt_measurable D).mul hf),lintegral_lintegral_swap (f := fun s t => ∫⁻ x, g (t,x)
      ∂area D v t s) (hm.comp measurable_swap).aemeasurable]
  refine setLIntegral_congr_fun (carrier_measurable J) fun t ht => ?_
  rw [coarea_area h ht (f := fun x => lapseExt D (t,x) * f (t,x))
    (((lapseExt_measurable D).mul hf).comp measurable_prodMk_left)]
  refine lintegral_congr fun s => lintegral_congr fun x => ?_
  exact congrArg (lapseExt D (t,x) * f (t,x) * ·) (congrArg ENNReal.ofReal
    (indicator_of_mem (show (t,x) ∈ space J M from ⟨ht,mem_univ _⟩) _)).symm

section Phase

variable {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A] {O : Set A} (P : PositivePhase D G O) {θ : A}

/-- For an optical phase the face measures are those of the optical slab. -/
theorem face_phase (hθ : θ ∈ O) (s : ℝ) :
    face D (P.phase θ) s = Optical.PhaseSlab.face P s θ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_face (of_phase P hθ) hf,Optical.PhaseSlab.lintegral_face P hf]
  simp only [area_phase P hθ]

end Phase

end Curvature.TransportCap
