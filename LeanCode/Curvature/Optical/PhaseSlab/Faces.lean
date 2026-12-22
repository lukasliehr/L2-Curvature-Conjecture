import Curvature.Optical.PhaseSlab.Sections
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Face and slab measures

For `st:fm136-1:optical-slab`. The face measure is `dt dA_{t,s,ω}` on `{u_ω = s}` and the slab
measure is `dV₄ = n dt dμ_t`. Both are measures on `ℝ × Σ` carried by the slab. Tonelli's theorem
gives the integrals over the times, and the coarea formula gives `dt dμ_t = ds (b dt dA)`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E]

section Slab

variable (D : NormalSlab J E M) {f : ℝ × M → ℝ≥0∞}

/-- The product measure `dt dμ_t` on the slab. -/
def flatVolume : Measure (ℝ × M) := (volume.restrict J.carrier) ⊗ₘ sliceKernel D

/-- The spacetime volume `dV₄ = n dt dμ_t` on the slab. -/
def slabVolume : Measure (ℝ × M) := (flatVolume D).withDensity fun p => ENNReal.ofReal (D.n p)

theorem lintegral_flatVolume (hf : Measurable f) :
    ∫⁻ p, f p ∂flatVolume D = ∫⁻ t in J.carrier, ∫⁻ x, f (t,x) ∂sliceVolume D t :=
  Measure.lintegral_compProd hf

omit [TopologicalSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem space_measurable : MeasurableSet (space J M) := (carrier_measurable J).prod .univ

/-- The measure `dt dμ_t` is carried by the slab. -/
theorem flatVolume_compl : flatVolume D (space J M)ᶜ = 0 := by
  rw [← lintegral_indicator_one space_measurable.compl,lintegral_flatVolume D
    (measurable_one.indicator space_measurable.compl)]
  refine setLIntegral_eq_zero_iff (carrier_measurable J) ?_ |>.mpr (.of_forall fun t ht => ?_)
  · exact Measurable.lintegral_kernel_prod_right' (κ := sliceKernel D)
      (measurable_one.indicator space_measurable.compl)
  · refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x => ?_)
    exact indicator_of_notMem (not_not.mpr (show (t,x) ∈ space J M from ⟨ht,mem_univ _⟩)) _

theorem flatVolume_restrict : (flatVolume D).restrict (space J M) = flatVolume D :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (flatVolume_compl D))

theorem lapse_aemeasurable : AEMeasurable (fun p => ENNReal.ofReal (D.n p)) (flatVolume D) := by
  rw [← flatVolume_restrict D]
  exact ((smooth_continuousOn (D.smooth_lapse)).aemeasurable space_measurable).ennreal_ofReal

/-- The lapse, extended by zero. -/
def lapseExt (p : ℝ × M) : ℝ≥0∞ := ENNReal.ofReal ((space J M).indicator D.n p)

omit [MeasurableSpace E] [BorelSpace E] in
theorem lapseExt_measurable : Measurable (lapseExt D) := by
  classical
  refine Measurable.ennreal_ofReal ?_
  rw [← piecewise_eq_indicator]
  exact (smooth_continuousOn (D.smooth_lapse)).measurable_piecewise continuousOn_const
    space_measurable

theorem slabVolume_eq : slabVolume D = (flatVolume D).withDensity (lapseExt D) := by
  refine withDensity_congr_ae ?_
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr (flatVolume_compl D)) fun p hp => ?_
  exact congrArg ENNReal.ofReal (indicator_of_mem (not_not.mp hp) _).symm

theorem lintegral_slabVolume_flat (hf : Measurable f) :
    ∫⁻ p, f p ∂slabVolume D = ∫⁻ p, lapseExt D p * f p ∂flatVolume D := by
  rw [slabVolume_eq,lintegral_withDensity_eq_lintegral_mul _ (lapseExt_measurable D) hf]
  rfl

/-- Tonelli's formula for the spacetime volume. -/
theorem lintegral_slabVolume (hf : Measurable f) :
    ∫⁻ p, f p ∂slabVolume D =
      ∫⁻ t in J.carrier, ∫⁻ x, ENNReal.ofReal (D.n (t,x)) * f (t,x) ∂sliceVolume D t := by
  rw [lintegral_slabVolume_flat D hf,lintegral_flatVolume D (f := fun p => lapseExt D p * f p)
    ((lapseExt_measurable D).mul hf)]
  refine setLIntegral_congr_fun (carrier_measurable J) fun t ht => lintegral_congr fun x => ?_
  exact congrArg (fun r => ENNReal.ofReal r * f (t,x))
    (indicator_of_mem (show (t,x) ∈ space J M from ⟨ht,mem_univ _⟩) _)

end Slab

section Face

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {s : ℝ} {θ : A}
    {f : ℝ × M → ℝ≥0∞}

/-- The face measures as an s-finite kernel of the level and the angle. -/
def faceKernel : Kernel (ℝ × A) (ℝ × M) :=
  Kernel.const _ (volume.restrict J.carrier) ⊗ₖ (sectionKernel P).comap
    (fun z : (ℝ × A) × ℝ => (z.2,z.1.1,z.1.2))
      (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd))

instance : IsSFiniteKernel (faceKernel P) := by
  unfold faceKernel
  infer_instance

/-- The measure `dt dA_{t,s,ω}` on the null hypersurface `{u_ω = s}`. -/
def face (s : ℝ) (θ : A) : Measure (ℝ × M) := faceKernel P (s,θ)

theorem lintegral_face (hf : Measurable f) (s : ℝ) (θ : A) :
    ∫⁻ p, f p ∂face P s θ = ∫⁻ t in J.carrier, ∫⁻ x, f (t,x) ∂sectionArea P t s θ :=
  Kernel.lintegral_compProd _ _ _ hf

/-- Integrals over the faces are jointly measurable in the parameters. -/
theorem measurable_face {Z : Type*} [MeasurableSpace Z] {f : Z × ℝ × M → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun z : Z × ℝ × A => ∫⁻ p, f (z.1,p) ∂face P z.2.1 z.2.2 := by
  have h : Measurable fun w : (Z × ℝ × A) × ℝ × M => f (w.1.1,w.2) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  exact Measurable.lintegral_kernel_prod_right' (κ := (faceKernel P).comap
    (fun z : Z × ℝ × A => z.2) measurable_snd) h

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology A] [MeasurableSpace A]
  [BorelSpace A] in
/-- The sheet is a Borel set. -/
theorem sheet_measurable (hθ : θ ∈ O) (s : ℝ) : MeasurableSet (sheet P s θ) :=
  measurableSet_on (smooth_continuousOn (smooth_phase P hθ)) space_measurable
    (measurableSet_singleton s) |> fun h => by
      convert h using 1
      exact Set.ext fun p => ⟨fun hp => ⟨⟨hp.1,mem_univ _⟩,hp.2⟩,fun hp => ⟨hp.1.1,hp.2⟩⟩

theorem face_outside (hθ : θ ∉ O) (s : ℝ) : face P s θ = 0 := by
  ext B hB
  rw [← lintegral_indicator_one hB,lintegral_face P (measurable_one.indicator hB)]
  simp only [sectionArea_outside P fun h : _ ∧ θ ∈ O => hθ h.2,lintegral_zero_measure,
    lintegral_zero,Measure.coe_zero,Pi.zero_apply]

/-- The face measure is carried by the null hypersurface. -/
theorem face_compl (hθ : θ ∈ O) (s : ℝ) : face P s θ (sheet P s θ)ᶜ = 0 := by
  have hm := (sheet_measurable P hθ s).compl
  rw [← lintegral_indicator_one hm,lintegral_face P (measurable_one.indicator hm)]
  refine (setLIntegral_congr_fun (g := fun _ => 0) (carrier_measurable J) fun t ht => ?_).trans
    lintegral_zero
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr (sectionArea_compl P t s θ)) fun x hx => ?_
  exact indicator_of_notMem (not_not.mpr (show (t,x) ∈ sheet P s θ from ⟨ht,not_not.mp hx⟩)) _

theorem face_ae (hθ : θ ∈ O) (s : ℝ) : ∀ᵐ p ∂face P s θ, p ∈ sheet P s θ :=
  ae_iff.mpr (face_compl P hθ s)

/-- An empty null hypersurface has measure zero. -/
theorem face_empty (h : sheet P s θ = ∅) : face P s θ = 0 := by
  by_cases hθ : θ ∈ O
  · have h0 := face_compl P hθ s
    rwa [h,compl_empty,Measure.measure_univ_eq_zero] at h0
  · exact face_outside P hθ s

/-- The null lapse, extended by zero. -/
def bExt (θ : A) (p : ℝ × M) : ℝ≥0∞ :=
  ENNReal.ofReal ((space J M ×ˢ O).indicator (Function.uncurry P.b) (p,θ))

omit [MeasurableSpace E] [BorelSpace E] in
theorem bExt_measurable (θ : A) : Measurable (bExt P θ) :=
  ((joint_measurable P joint_b).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ,G) ∞ A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] in
theorem bExt_eq (hθ : θ ∈ O) {p : ℝ × M} (hp : p.1 ∈ J.carrier) :
    bExt P θ p = ENNReal.ofReal (P.b p θ) := congrArg ENNReal.ofReal
  (indicator_of_mem (show (p,θ) ∈ space J M ×ˢ O from ⟨⟨hp,mem_univ _⟩,hθ⟩) _)

/-- The coarea formula `dt dμ_t = ds (b dt dA)` on the slab. -/
theorem coarea_flat (hθ : θ ∈ O) (hf : Measurable f) :
    ∫⁻ p, f p ∂flatVolume D =
      ∫⁻ s, ∫⁻ p, f p * ENNReal.ofReal (P.b p θ) ∂face P s θ := by
  have hg : Measurable fun p => f p * bExt P θ p := hf.mul (bExt_measurable P θ)
  have hr (s : ℝ) : ∫⁻ p, f p * ENNReal.ofReal (P.b p θ) ∂face P s θ =
      ∫⁻ p, f p * bExt P θ p ∂face P s θ := by
    refine lintegral_congr_ae ?_
    filter_upwards [face_ae P hθ s] with p hp
    exact congrArg (f p * ·) (bExt_eq P hθ hp.1).symm
  have hm : Measurable fun z : ℝ × ℝ => ∫⁻ x, f (z.1,x) * bExt P θ (z.1,x)
      ∂sectionArea P z.1 z.2 θ := by
    have h := (measurable_section_integral P (Z := Unit) (f := fun z => f z.2 * bExt P θ z.2)
      (hg.comp measurable_snd)).comp (measurable_const.prodMk (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const)) :
          Measurable fun z : ℝ × ℝ => ((),z.1,z.2,θ))
    exact h
  simp only [hr,lintegral_face P hg]
  rw [lintegral_flatVolume D hf,lintegral_lintegral_swap (f := fun s t => ∫⁻ x,
    f (t,x) * bExt P θ (t,x) ∂sectionArea P t s θ) (hm.comp measurable_swap).aemeasurable]
  refine setLIntegral_congr_fun (carrier_measurable J) fun t ht => ?_
  rw [coarea_slice P ht hθ (f := fun x => f (t,x)) (hf.comp measurable_prodMk_left)]
  exact lintegral_congr fun s => lintegral_congr fun x =>
    congrArg (f (t,x) * ·) (bExt_eq P hθ (p := (t,x)) ht).symm

/-- The coarea formula `dV₄ = ds (n b dt dA)` for the spacetime volume. -/
theorem coarea_slab (hθ : θ ∈ O) (hf : Measurable f) :
    ∫⁻ p, f p ∂slabVolume D =
      ∫⁻ s, ∫⁻ p, f p * ENNReal.ofReal (D.n p * P.b p θ) ∂face P s θ := by
  rw [lintegral_slabVolume_flat D hf,coarea_flat P hθ (f := fun p => lapseExt D p * f p)
    ((lapseExt_measurable D).mul hf)]
  refine lintegral_congr fun s => lintegral_congr_ae ?_
  filter_upwards [face_ae P hθ s] with p hp
  have hn : lapseExt D p = ENNReal.ofReal (D.n p) :=
    congrArg ENNReal.ofReal (indicator_of_mem (show p ∈ space J M from ⟨hp.1,mem_univ _⟩) _)
  rw [hn,ENNReal.ofReal_mul (D.positive p.1 hp.1 p.2).le]
  ring

end Face

end Curvature.Optical.PhaseSlab
