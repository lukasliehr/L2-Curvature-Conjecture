import Curvature.Initial.TangentialAdjoints.Density
import Curvature.Measure.Divergence.Parts

/-!
# Compact integration on the transverse open set

For `st:initial-dd:twice-lemma`, first restrict the metric volume
to the open integration domain. No property of the Cartesian metric
outside its given domain is used. Work with both real components
of a compactly supported complex field.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

namespace Metric
variable (M : Metric) {U K : Set Ambient}

theorem volume_restrict (ho : IsOpen U) (hs : U ⊆ M.Ω) :
    M.volumeG.restrict U =
      (volume.restrict U).withDensity (fun x => ENNReal.ofReal (M.J x)) := by
  rw [volumeG,Measure.restrict_restrict ho.measurableSet,inter_eq_left.mpr hs,
    Continuity.dV,restrict_withDensity ho.measurableSet]
  rfl

theorem weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen U) (hs : U ⊆ M.Ω) (F : Ambient → E) :
    (IntegrableOn F U M.volumeG ↔ IntegrableOn (fun x => M.J x • F x) U) ∧
    (∫ x in U, F x ∂M.volumeG) = ∫ x in U, M.J x • F x := by
  let w := fun x => ENNReal.ofReal (M.J x)
  have hw : AEMeasurable w (volume.restrict U) :=
    ((M.J_regular.continuousOn.mono hs).aemeasurable ho.measurableSet).ennreal_ofReal
  have ht : ∀ᵐ x ∂volume.restrict U, w x < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (w x).toReal • F x) =ᵐ[volume.restrict U] fun x => M.J x • F x := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [show (w x).toReal = M.J x from ENNReal.toReal_ofReal (M.J_pos (hs hx)).le]
  simp only [IntegrableOn,M.volume_restrict ho hs]
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hw ht).trans (integrable_congr he),
    (integral_withDensity_eq_integral_toReal_smul₀ hw ht F).trans (integral_congr_ae he)⟩

theorem integrable_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen U) (hs : U ⊆ M.Ω) (hk : IsCompact K) (hku : K ⊆ U)
    {F : Ambient → E} (hf : ContinuousOn F U) (hz : ∀ x ∈ U \ K, F x = 0) :
    IntegrableOn F U M.volumeG := by
  apply (M.weighted_integral ho hs F).1.mpr
  have h := (M.J_regular.continuousOn.mono (hku.trans hs)).smul (hf.mono hku)
  exact (h.integrableOn_compact hk).of_forall_sdiff_eq_zero ho.measurableSet
    fun x hx => by simp [hz x hx]

theorem integral_div (ho : IsOpen U) (hs : U ⊆ M.Ω) (hk : IsCompact K) (hku : K ⊆ U)
    {V : Ambient → Ambient} (hv : ContDiffOn ℝ 1 V U) (hz : ∀ x ∈ U \ K, V x = 0) :
    (∫ x in U, M.div V x ∂M.volumeG) = 0 := by
  rw [(M.weighted_integral ho hs _).2]
  refine Eq.trans (setIntegral_congr_fun ho.measurableSet ?_)
    (integral_trace_compact (EuclideanSpace.basisFun (Fin 3) ℝ) ho hk hku
      (((M.J_regular.mono hs).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).smul hv)
      (fun x hx => by simp [hz x hx]))
  intro x hx
  exact M.divergence_density (hs hx) ((hv.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero)

theorem div_zero (ho : IsOpen U) (hk : IsCompact K) {V : Ambient → Ambient}
    (hz : ∀ y ∈ U \ K, V y = 0) {x : Ambient} (hx : x ∈ U \ K) : M.div V x = 0 := by
  have he : V =ᶠ[𝓝 x] fun _ => 0 :=
    by filter_upwards [(ho.sdiff hk.isClosed).mem_nhds hx] with y hy using hz y hy
  rw [M.div_trace,nabla,he.fderiv_eq,he.eq_of_nhds]
  simp

theorem complexDiv_regular {n : ℕ∞ω} (ho : IsOpen U) (hs : U ⊆ M.Ω) (hn : n + 1 ≤ 2)
    {W : ComplexField} (hr : ContDiffOn ℝ (n + 1) W.1 U) (hi : ContDiffOn ℝ (n + 1) W.2 U) :
    ContDiffOn ℝ n (M.complexDiv W) U := by
  have hR := Complex.ofRealCLM.contDiff.comp_contDiffOn (M.div_regular ho hs hn hr)
  have hI := Complex.ofRealCLM.contDiff.comp_contDiffOn (M.div_regular ho hs hn hi)
  refine (hR.add (hI.mul (contDiffOn_const (c := Complex.I)))).congr fun x _ => ?_
  exact (Complex.re_add_im (M.complexDiv W x)).symm

theorem complexDiv_zero (ho : IsOpen U) (hk : IsCompact K) {W : ComplexField}
    (hz : ∀ y ∈ U \ K, W.1 y = 0 ∧ W.2 y = 0) {x : Ambient} (hx : x ∈ U \ K) :
    M.complexDiv W x = 0 := by
  rw [complexDiv,M.div_zero ho hk (fun y hy => (hz y hy).1) hx,
    M.div_zero ho hk (fun y hy => (hz y hy).2) hx]
  rfl

theorem integral_complexDiv (ho : IsOpen U) (hs : U ⊆ M.Ω) (hk : IsCompact K) (hku : K ⊆ U)
    {W : ComplexField} (hr : ContDiffOn ℝ 1 W.1 U) (hi : ContDiffOn ℝ 1 W.2 U)
    (hz : ∀ y ∈ U \ K, W.1 y = 0 ∧ W.2 y = 0) :
    (∫ x in U, M.complexDiv W x ∂M.volumeG) = 0 := by
  have hw := M.complexDiv_regular ho hs (by norm_num : (0:ℕ∞ω) + 1 ≤ 2) hr hi
  have hf := M.integrable_compact ho hs hk hku hw.continuousOn
    (fun _ hx => M.complexDiv_zero ho hk hz hx)
  apply Complex.ext
  · refine (integral_re hf).symm.trans ?_
    exact M.integral_div ho hs hk hku hr fun y hy => (hz y hy).1
  · refine (integral_im hf).symm.trans ?_
    exact M.integral_div ho hs hk hku hi fun y hy => (hz y hy).2

end Metric
end Curvature.Initial.Double
