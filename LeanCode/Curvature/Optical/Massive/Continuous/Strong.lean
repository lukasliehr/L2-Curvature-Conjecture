import Curvature.Heat.Parameter.Selection
import Curvature.Sharp.Setting.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Uniformly bounded strongly continuous families

The topology on the parameter is independent of the measure used
for the output. Continuity on a dense core and one uniform bound
suffice, with no assertion of operator-norm continuity.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Massive

variable {I E F G : Type*} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

structure Strong (A : I → E →L[ℂ] F) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  opNorm : ∀ t, ‖A t‖ ≤ C
  continuous : ∀ x, Continuous (fun t => A t x)

namespace Strong

variable {A : I → E →L[ℂ] F} {B : I → F →L[ℂ] G} {C D : ℝ}

theorem bound (h : Strong A C) (t : I) (x : E) : ‖A t x‖ ≤ C * ‖x‖ :=
  (A t).le_of_opNorm_le (h.opNorm t) x

theorem mono (h : Strong A C) (hle : C ≤ D) : Strong A D :=
  ⟨h.nonneg.trans hle,fun t => (h.opNorm t).trans hle,h.continuous⟩

theorem of_dense (hC : 0 ≤ C) (hb : ∀ t, ‖A t‖ ≤ C) {S : Set E} (hd : Dense S)
    (hc : ∀ x ∈ S, Continuous (fun t => A t x)) : Strong A C := by
  refine ⟨hC,hb,fun x => continuous_iff_continuousAt.mpr fun t =>
    Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hp : 0 < 4 * (C+1) := by positivity
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε / (4*(C+1))) (by positivity)
  have he (r : I) : dist (A r x) (A r y) < ε / 4 := by
    rw [dist_eq_norm,← map_sub]
    refine ((A r).le_of_opNorm_le (hb r) _).trans_lt ?_
    rw [dist_eq_norm,lt_div_iff₀ hp] at hxy
    nlinarith only [hxy,norm_nonneg (x-y)]
  filter_upwards [Metric.tendsto_nhds.mp ((hc y hy).tendsto t) (ε/2) (by positivity)]
    with s hs
  exact (dist_triangle (A s x) (A s y) (A t x)).trans_lt (by
    linarith only [he s,he t,hs,dist_triangle (A s y) (A t y) (A t x),
      dist_comm (A t y) (A t x)])

theorem joint (h : Strong A C) : Continuous (fun p : I × E => A p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hi : Tendsto (fun q : I × E => A q.1 (q.2-p.2)) (𝓝 p) (𝓝 0) := by
    have hh := ((continuous_snd.tendsto p).sub_const p.2).norm.const_mul C
    rw [sub_self,norm_zero,mul_zero] at hh
    exact squeeze_zero_norm (fun q => h.bound q.1 _) hh
  have hj := ((h.continuous p.2).tendsto p.1).comp (continuous_fst.tendsto p)
  simpa only [ContinuousAt,Function.comp_def,map_sub,sub_add_cancel,zero_add] using hi.add hj

theorem comp (hB : Strong B D) (hA : Strong A C) :
    Strong (fun t => (B t).comp (A t)) (D*C) :=
  ⟨mul_nonneg hB.nonneg hA.nonneg,fun t => ((B t).opNorm_comp_le (A t)).trans
    (mul_le_mul (hB.opNorm t) (hA.opNorm t) (norm_nonneg _) hB.nonneg),
    fun x => hB.joint.comp (continuous_id.prodMk (hA.continuous x))⟩

theorem const (U : E →L[ℂ] F) (hC : 0 ≤ C) (hu : ‖U‖ ≤ C) :
    Strong (fun _ : I => U) C := ⟨hC,fun _ => hu,fun _ => continuous_const⟩

theorem inverse {U : I → E ≃L[ℂ] F}
    (h : Strong (fun t => (U t).toContinuousLinearMap) C)
    (hD : 0 ≤ D) (hi : ∀ t, ‖(U t).symm.toContinuousLinearMap‖ ≤ D) :
    Strong (fun t => (U t).symm.toContinuousLinearMap) D := by
  refine ⟨hD,hi,fun y => continuous_iff_continuousAt.mpr fun t => ?_⟩
  let x := (U t).symm y
  have hh : Tendsto (fun s => y - U s x) (𝓝 t) (𝓝 0) := by
    have ht := ((h.continuous x).tendsto t).const_sub y
    simpa only [ContinuousLinearEquiv.coe_coe,x,ContinuousLinearEquiv.apply_symm_apply,sub_self]
      using ht
  have hz : Tendsto (fun s => (U s).symm (y - U s x)) (𝓝 t) (𝓝 0) := by
    have ht := hh.norm.const_mul D
    rw [norm_zero,mul_zero] at ht
    exact squeeze_zero_norm (fun s => (U s).symm.toContinuousLinearMap.le_of_opNorm_le (hi s) _) ht
  rw [ContinuousAt,← tendsto_sub_nhds_zero_iff]
  simpa only [map_sub,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.coe_coe,x] using hz

section Measurable
variable [MeasurableSpace I] [OpensMeasurableSpace I] [SecondCountableTopology I]
  [PseudoMetrizableSpace I]

theorem stronglyMeasurable (h : Strong A C) {u : I → E} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => A t (u t)) :=
  h.joint.comp_stronglyMeasurable (continuous_id.stronglyMeasurable.prodMk hu)

theorem aestronglyMeasurable (h : Strong A C) {μ : Measure I} {u : I → E}
    (hu : AEStronglyMeasurable u μ) : AEStronglyMeasurable (fun t => A t (u t)) μ :=
  h.joint.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hu)

end Measurable

omit [TopologicalSpace I] in
theorem congr [MeasurableSpace I] (A : I → E →L[ℂ] F) {μ : Measure I} {u v : I → E}
    (he : u =ᵐ[μ] v) : (fun t => A t (u t)) =ᵐ[μ] fun t => A t (v t) :=
  he.mono fun t ht => congrArg (A t) ht

end Strong
end Curvature.Optical.Massive
