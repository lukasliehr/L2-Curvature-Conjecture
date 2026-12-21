import Curvature.Fourier.GraphTrace.Vertical

/-!
# A single representative for all measurable graph restrictions

The extension into bounded continuous lines gives one Borel function,
independent of the graph. The exceptional set in the uniqueness
statement is a set of horizontal points, with equality at every height.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff Topology Distributions BoundedContinuousFunction
noncomputable section

namespace Curvature.Fourier.GraphTrace
open Sobolev (L2Class Domain Hs)
open HyperplaneTrace (Test Model time function smooth vertical compact constant constant_sq
  constant_nonneg)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {𝕜 X : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Model 𝕜 (1+d) E X) [CompleteSpace E]
    {σ : Domain d → ℝ} (hσ : Measurable σ)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def version (u : X) (z : ℝ × Domain d) : E := lines M u z.2 z.1

theorem version_measurable (u : X) : StronglyMeasurable (version M u) :=
  continuous_eval.comp_stronglyMeasurable
    (((Lp.stronglyMeasurable (lines M u)).comp_measurable measurable_snd).prodMk
      continuous_fst.stronglyMeasurable)

theorem version_continuous (u : X) (y : Domain d) :
    Continuous (fun t => version M u (t,y)) := (lines M u y).continuous

def Represents (u : X) (V : ℝ × Domain d → E) : Prop :=
  V =ᵐ[volume.prod volume] M.read u ∘ prependTime d ∧
  ∀ y, Continuous (fun t => V (t,y))

theorem version_test (φ : Test (1+d) E) :
    version M (M.core φ) =ᵐ[volume.prod volume] M.read (M.core φ) ∘ prependTime d := by
  refine EventuallyEq.trans ?_ ((measurePreserving_prependTime d).quasiMeasurePreserving.ae_eq_comp
    (M.value φ)).symm
  have he : ⇑(lines M (M.core φ)) =ᵐ[volume] line φ := by
    rw [lines_core]
    exact (line_mem φ 2).coeFn_toLp
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp he] with p hp
  exact congrArg (fun z : ℝ →ᵇ E => z p.1) hp

theorem represents (u : X) : Represents M u (version M u) := by
  refine ⟨?_,version_continuous M u⟩
  obtain ⟨z,hz,hs⟩ := mem_closure_iff_seq_limit.mp (M.dense u)
  choose φ hφ using hz
  have ht : Tendsto (fun n => M.core (φ n)) atTop (𝓝 u) :=
    hs.congr fun n => (hφ n).symm
  obtain ⟨a,ha,ha'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((lines M).continuous.tendsto _).comp ht)).exists_seq_tendsto_ae
  obtain ⟨b,hb,hb'⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((M.read.continuous.tendsto _).comp (ht.comp ha.tendsto_atTop))).exists_seq_tendsto_ae
  have hx := (measurePreserving_prependTime d).quasiMeasurePreserving.ae hb'
  have hy : ∀ᵐ z : ℝ × Domain d ∂volume.prod volume,
      Tendsto (fun n => lines M (M.core (φ (a n))) z.2) atTop (𝓝 (lines M u z.2)) :=
    Measure.quasiMeasurePreserving_snd.ae ha'
  filter_upwards [hx,hy,ae_all_iff.mpr (fun n => version_test M (φ n))] with p hp hq he
  have hv := (continuous_eval_const p.1).tendsto _ |>.comp (hq.comp hb.tendsto_atTop)
  exact tendsto_nhds_unique (hv.congr fun n => he (a (b n))) hp

omit [CompleteSpace E] in
theorem unique_lines {u : X} {V W : ℝ × Domain d → E} (hV : Represents M u V)
    (hW : Represents M u W) :
    ∀ᵐ y ∂volume, ∀ t, V (t,y) = W (t,y) := by
  have he := (Measure.measurePreserving_swap (μ := (volume : Measure (Domain d)))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp
    (hV.1.trans hW.1.symm)
  filter_upwards [Measure.ae_ae_eq_curry_of_prod he] with y hy
  exact congrFun (Measure.eq_of_ae_eq hy (hV.2 y) (hW.2 y))

include hσ in
theorem value_mem (u : X) :
    MemLp (fun y => version M u (σ y,y)) 2 volume := by
  refine (Lp.memLp (lines M u)).norm.mono'
    (((version_measurable M u).comp_measurable (hσ.prodMk measurable_id)).aestronglyMeasurable) ?_
  exact .of_forall fun y => (lines M u y).norm_coe_le_norm _

def trace (hσ : Measurable σ) : X →L[𝕜] L2Class d E := by
  let L : X →ₗ[𝕜] L2Class d E := {
    toFun u := (value_mem M hσ u).toLp _
    map_add' u v := by
      apply Lp.ext
      refine (value_mem M hσ (u+v)).coeFn_toLp.trans
        (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      refine EventuallyEq.trans ?_ (((value_mem M hσ u).coeFn_toLp.add
        (value_mem M hσ v).coeFn_toLp).symm)
      filter_upwards [Lp.coeFn_add (lines M u) (lines M v)] with y hy
      simp only [version,map_add,hy,Pi.add_apply,BoundedContinuousFunction.add_apply]
    map_smul' c u := by
      apply Lp.ext
      refine (value_mem M hσ (c • u)).coeFn_toLp.trans
        (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
      refine EventuallyEq.trans ?_ (((value_mem M hσ u).coeFn_toLp.const_smul c).symm)
      filter_upwards [Lp.coeFn_smul c (lines M u)] with y hy
      simp only [version,map_smul,hy,Pi.smul_apply,BoundedContinuousFunction.smul_apply] }
  refine L.mkContinuous constant fun u => le_trans ?_
    ((lines M).le_of_opNorm_le (norm_lines M) u)
  exact Lp.norm_le_norm_of_ae_le ((value_mem M hσ u).coeFn_toLp.mono fun y hy =>
    (congrArg norm hy).trans_le ((lines M u y).norm_coe_le_norm _))

include hσ

theorem trace_ae (u : X) :
    ⇑(trace M hσ u) =ᵐ[volume] fun y => version M u (σ y,y) :=
  (value_mem M hσ u).coeFn_toLp

theorem trace_version {u : X} {V : ℝ × Domain d → E} (h : Represents M u V) :
    ⇑(trace M hσ u) =ᵐ[volume] fun y => V (σ y,y) :=
  (trace_ae M hσ u).trans ((unique_lines M (represents M u) h).mono fun y hy => hy (σ y))

theorem continuous_value {u : X} {V : Domain (1+d) → E} (hc : Continuous V)
    (h : ⇑(M.read u) =ᵐ[volume] V) :
    ⇑(trace M hσ u) =ᵐ[volume] fun y => V (prependTime d (σ y,y)) :=
  trace_version M hσ (V := V ∘ prependTime d)
    ⟨(measurePreserving_prependTime d).quasiMeasurePreserving.ae_eq_comp h.symm,
      fun _ => (hc.comp (prependTime d).continuous).comp (continuous_id.prodMk continuous_const)⟩

theorem test (φ : Test (1+d) E) :
    ⇑(trace M hσ (M.core φ)) =ᵐ[volume] fun y => φ (prependTime d (σ y,y)) :=
  continuous_value M hσ φ.continuous (M.value φ)

theorem unique (A : X →L[𝕜] L2Class d E)
    (h : ∀ φ : Test (1+d) E, ⇑(A (M.core φ)) =ᵐ[volume]
      fun y => φ (prependTime d (σ y,y))) : A = trace M hσ :=
  M.unique fun φ => Lp.ext ((h φ).trans (test M hσ φ).symm)

theorem trace_le (u : X) : ‖trace M hσ u‖ ≤ ‖lines M u‖ :=
  Lp.norm_le_norm_of_ae_le ((trace_ae M hσ u).mono fun y hy =>
    (congrArg norm hy).trans_le ((lines M u y).norm_coe_le_norm _))

theorem trace_product (u : X) :
    ‖trace M hσ u‖^2 ≤ ‖M.read u‖ * ‖dt M u‖ ∧
    ‖M.read u‖ * ‖dt M u‖ ≤ 1/2 * ‖u‖^2 :=
  ⟨(pow_le_pow_left₀ (norm_nonneg _) (trace_le M hσ u) 2).trans (product M u),half M u⟩

theorem trace_norm : ‖trace M hσ‖ ≤ constant :=
  (trace M hσ).opNorm_le_bound constant_nonneg fun u =>
    (trace_le M hσ u).trans ((lines M).le_of_opNorm_le (norm_lines M) u)

omit hσ in
theorem trace_four (M : Model 𝕜 (1+2) E X) {σ : Domain 2 → ℝ} (hs : Measurable σ) (u : X) :
    eLpNorm ⇑(trace M hs u) 4 volume ≤ ENNReal.ofReal fourCost * ‖u‖ₑ :=
  (eLpNorm_mono_ae ((trace_ae M hs u).mono fun y hy =>
    (congrArg norm hy).trans_le ((lines M u y).norm_coe_le_norm _))).trans (four M u)

end Curvature.Fourier.GraphTrace
