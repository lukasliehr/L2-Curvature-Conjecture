import Curvature.Measure.Coarea.NullMeasures.Local

/-!
# The two measures on a fixed level

For sc:coarea:null-measures (ii), integrate the actual section areas
in physical time. The resulting measure is supported on the given
sheet subtype. The null measure has the additional lapse weight.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {f : M → ℝ≥0∞}

namespace NullSetting

open Classical in
def sheetSection (s r : ℝ) : Measure (Sheet u s) :=
  if hr : r ∈ J.carrier then
    (h.area ⟨r,hr⟩ s).map (h.sectionToSheet ⟨r,hr⟩ s) else 0

def nuT (s : ℝ) : Measure (Sheet u s) := (volume.restrict J.carrier).bind (h.sheetSection s)

def nuL (s : ℝ) : Measure (Sheet u s) :=
  (h.nuT s).withDensity fun q => ENNReal.ofReal (h.n q.val)

omit [BorelSpace M] in
theorem sheetSection_eq (s : ℝ) (r : J) :
    h.sheetSection s r.val = (h.area r s).map (h.sectionToSheet r s) := by
  rw [sheetSection,dif_pos r.property]

omit [BorelSpace M] in
theorem sheetSection_outside (s : ℝ) {r : ℝ} (hr : r ∉ J.carrier) :
    h.sheetSection s r = 0 := by
  rw [sheetSection,dif_neg hr]

theorem sheetSection_map (s r : ℝ) :
    (h.sheetSection s r).map Subtype.val = h.sectionMeasure r s := by
  by_cases hr : r ∈ J.carrier
  · let a : J := ⟨r,hr⟩
    rw [h.sheetSection_eq s a, h.sectionMeasure_eq a, Measure.map_map measurable_subtype_coe
      (h.sectionToSheet_embedding a s).continuous.measurable]
    rfl
  · rw [h.sheetSection_outside s hr, h.section_outside hr, Measure.map_zero]

theorem lintegral_sheetSection (s : ℝ) (r : J) {F : Sheet u s → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂h.sheetSection s r.val) =
      ∫⁻ x, F (h.sectionToSheet r s x) ∂h.area r s := by
  rw [h.sheetSection_eq,lintegral_map hF (h.sectionToSheet_embedding r s).continuous.measurable]

variable [SecondCountableTopology M]

theorem measurable_sheetSection (s : ℝ) : Measurable (h.sheetSection s) := by
  have hc : MeasurableSet {x | u x = s} :=
    (isClosed_eq (scalar_contMDiff h.smooth_u).continuous continuous_const).measurableSet
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hm : MeasurableSet (Subtype.val '' A) := MeasurableSet.subtype_image hc hA
  have he (r : ℝ) : h.sheetSection s r A = h.sectionMeasure r s (Subtype.val '' A) := by
    rw [← h.sheetSection_map, Measure.map_apply measurable_subtype_coe hm,
      Set.preimage_image_eq _ Subtype.val_injective]
  simp_rw [he]
  exact (Measure.measurable_coe hm).comp
    (h.measurable_sectionMeasure.comp (measurable_id.prodMk measurable_const))

theorem nuT_apply (s : ℝ) {A : Set (Sheet u s)} (hA : MeasurableSet A) :
    h.nuT s A = ∫⁻ r in J.carrier, h.sheetSection s r A :=
  Measure.bind_apply hA (h.measurable_sheetSection s).aemeasurable

theorem lintegral_nuT (s : ℝ) {F : Sheet u s → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂h.nuT s) = ∫⁻ r in J.carrier, ∫⁻ q, F q ∂h.sheetSection s r :=
  Measure.lintegral_bind (h.measurable_sheetSection s).aemeasurable hF.aemeasurable

omit [SecondCountableTopology M] in
theorem lintegral_nuL (s : ℝ) {F : Sheet u s → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂h.nuL s) =
      ∫⁻ q, F q * ENNReal.ofReal (h.n q.val) ∂h.nuT s := by
  have hn : Measurable (fun x : Sheet u s => ENNReal.ofReal (h.n x.val)) := (h.toTemporalSlab.lapse_continuous.measurable.comp
    (measurable_subtype_coe (p := fun q => u q = s))).ennreal_ofReal
  rw [nuL, lintegral_withDensity_eq_lintegral_mul _ hn hF]
  exact lintegral_congr fun _ => mul_comm _ _

theorem lintegral_nuL_time (s : ℝ) {F : Sheet u s → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂h.nuL s) =
      ∫⁻ r in J.carrier, ∫⁻ q, F q * ENNReal.ofReal (h.n q.val) ∂h.sheetSection s r := by
  rw [h.lintegral_nuL s hF]
  exact h.lintegral_nuT s
    (hF.mul (h.toTemporalSlab.lapse_continuous.measurable.comp measurable_subtype_coe).ennreal_ofReal)

theorem nuL_apply (s : ℝ) {A : Set (Sheet u s)} (hA : MeasurableSet A) :
    h.nuL s A = ∫⁻ r in J.carrier, ∫⁻ q in A, ENNReal.ofReal (h.n q.val) ∂h.sheetSection s r := by
  have H := h.lintegral_nuL_time s (F := A.indicator (1 : Sheet u s → ℝ≥0∞))
    (measurable_const.indicator hA)
  rw [lintegral_indicator_one hA] at H
  rw [H]
  apply lintegral_congr
  intro r
  rw [← lintegral_indicator hA]
  exact lintegral_congr fun q => by by_cases h : q ∈ A <;> simp [h]

theorem nuT_section (s r : ℝ) : h.nuT s {q | t q.val = r} = 0 := by
  let A : Set (Sheet u s) := {q | t q.val = r}
  have hm : MeasurableSet A :=
    (isClosed_eq (h.clock.continuous.comp continuous_subtype_val) continuous_const).measurableSet
  rw [h.nuT_apply s hm]
  apply lintegral_congr_ae (g := fun _ => 0) _ |>.trans (lintegral_zero)
  have hn : ∀ᵐ a : ℝ ∂volume, a ≠ r := by simp [ae_iff]
  filter_upwards [ae_restrict_mem J.connected.measurableSet,ae_restrict_of_ae hn] with a ha har
  let b : J := ⟨a,ha⟩
  have he : h.sectionToSheet b s ⁻¹' A = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q hq
    exact har ((h.toTemporalSlab.level b q.val).symm.trans hq)
  rw [h.sheetSection_eq s b, Measure.map_apply (h.sectionToSheet_embedding b s).continuous.measurable hm,
    he,measure_empty]

theorem nuL_section (s r : ℝ) : h.nuL s {q | t q.val = r} = 0 :=
  withDensity_absolutelyContinuous _ _ (h.nuT_section s r)

end NullSetting
end Curvature.Coarea
