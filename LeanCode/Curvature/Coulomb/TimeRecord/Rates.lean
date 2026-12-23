import Curvature.Connection.Temporal.Arrays
import Curvature.Coulomb.TimeRecord.Input

/-!
# Paths with one time derivative

For `st:fd198-1:time-record`. If a smooth field on the closed slab is a path of class `C¹` in `C_b⁰`
or in `H^m`, then the derivative in the norm is represented by the classical time derivative, also
at both caps. Hence the values and the classical time derivatives are continuous paths. Linear maps
act on continuous paths in `L^p` and on the gradients.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSmooth)
open Connection.Buffer (Cb H Path)
open Connection.Temporal (path_zero_iff)
open Coulomb.Window (BoundedPath LpPath SobolevPath class_derivative evaluation lpPath_iff
  path_mono)
open Harmonic (X)
open LowReference (ClassB ClassH linear_derivative partial_linear smooth_time spaceGradient
  time_derivative timeDerivative window)
open Sobolev (Gradient)

section Lebesgue

variable {α V W : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
  [MeasurableSpace V] [NormedAddCommGroup W] [MeasurableSpace W] {I : Set ℝ} {p : ℝ≥0∞}

/-- A path depends only on its slices over the time set. -/
theorem lpPath_congr {u v : ℝ → α → V} (h : LpPath I p μ u) (he : ∀ t ∈ I, u t = v t) :
    LpPath I p μ v := by
  refine ⟨fun t ht => he t ht ▸ h.borel t ht,fun t ht => he t ht ▸ h.finite t ht,fun t ht => ?_⟩
  refine (h.continuous t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [he t ht,he s hs]

/-- Continuous linear maps act on continuous paths in `L^p`. -/
theorem lpPath_linear [NormedSpace ℝ V] [NormedSpace ℝ W] [BorelSpace V] [BorelSpace W]
    (T : V →L[ℝ] W) {v : ℝ → α → V} (h : LpPath I p μ v) : LpPath I p μ fun t x => T (v t x) := by
  have hb (u : α → V) : eLpNorm (fun x => T (u x)) p μ ≤ ‖T‖₊ • eLpNorm u p μ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (.of_forall fun x => T.le_opNNNorm (u x)) p
  refine ⟨fun t ht => T.continuous.measurable.comp (h.borel t ht),fun t ht =>
    (hb _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (h.finite t ht)),fun t ht => ?_⟩
  have hc : Tendsto (fun s => ‖T‖₊ • eLpNorm (v s - v t) p μ) (𝓝[I] t) (𝓝 0) := by
    have hm := ENNReal.Tendsto.const_mul (h.continuous t ht)
      (Or.inr (ENNReal.coe_ne_top (r := ‖T‖₊)))
    rwa [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
    fun s => le_trans (le_of_eq (congrArg (eLpNorm · p μ) (funext fun x => ?_))) (hb _)
  simp only [Pi.sub_apply,map_sub]

end Lebesgue

/-! ### Derivatives in the norm -/

variable {s b : ℝ}

theorem path_rate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hsb : s < b) {y : ℝ → F}
    (h : Path s b 1 y) : ContinuousOn y (Icc s b) ∧
      ContinuousOn (derivWithin y (Icc s b)) (Icc s b) ∧
      ∀ t ∈ Icc s b, HasDerivWithinAt y (derivWithin y (Icc s b) t) (Icc s b) t := by
  rw [Connection.Buffer.Path,if_neg hsb.ne] at h
  have h' : ContDiffOn ℝ 1 y (Icc s b) := h
  exact ⟨h'.continuousOn,h'.continuousOn_derivWithin (uniqueDiffOn_Icc hsb) le_rfl,
    fun t ht => (h'.differentiableOn one_ne_zero t ht).hasDerivWithinAt⟩

section Bounded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A continuous path of bounded continuous functions is a continuous path in `L^∞`. -/
theorem supremum_path {F : ℝ → Cb 0 V} {g : ℝ → X → V} (hF : ContinuousOn F (Icc s b))
    (he : ∀ t ∈ Icc s b, Cb.field (F t) = g t) : LpPath (Icc s b) ⊤ volume g := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← he t ht]
    exact (Cb.regular (F t)).continuous.measurable
  · refine eLpNormEssSup_lt_top_of_ae_bound (C := ‖F t‖) (.of_forall fun x => ?_)
    rw [← he t ht]
    exact Cb.norm_le _ x
  · have h := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp (hF t ht))
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [Pi.sub_apply,← he t ht,← he r hr]
    exact Cb.norm_le (F r - F t) x

/-- A smooth field with a `C¹` path in `C_b⁰` and its classical time derivative are continuous in
`L^∞`. -/
theorem bounded_rate (hsb : s < b) {f : ChartPoint → V} (hf : ChartSmooth (window s b) f)
    (h : BoundedPath s b 1 0 fun t x => f (t,x)) :
    LpPath (Icc s b) ⊤ volume (fun t (x : X) => f (t,x)) ∧
      LpPath (Icc s b) ⊤ volume fun t (x : X) => timeDerivative s b f (t,x) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := path_rate hsb hF
  refine ⟨supremum_path h₁ he,supremum_path h₂ fun t ht => funext fun x => ?_⟩
  have h₄ := (evaluation 0 x : Cb 0 V →L[ℝ] V).hasFDerivAt.comp_hasDerivWithinAt t (h₃ t ht)
  have h₅ := (time_derivative hsb hf ht x).congr (f₁ := evaluation 0 x ∘ F)
    (fun r hr => congrFun (he r hr) x) (congrFun (he t ht) x)
  exact (uniqueDiffOn_Icc hsb t ht).eq_deriv _ h₄ h₅

end Bounded

section Square

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The time derivatives of finite order contain the first one. -/
theorem bounded_first {k : ℕ} {f : ℝ → X → V} (h : BoundedPath s b ⊤ k f) :
    BoundedPath s b 1 k f := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨F,path_mono le_top hF,he⟩

theorem sobolev_first {k : ℕ} {f : ℝ → X → V} (h : SobolevPath s b ⊤ k f) :
    SobolevPath s b 1 k f := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨F,path_mono le_top hF,he⟩

/-- A smooth field with a `C¹` path in `H^m` and its classical time derivative are continuous in
`H^m`. -/
theorem sobolev_rate {m : ℕ} (hsb : s < b) {f : ChartPoint → V} (hf : ChartSmooth (window s b) f)
    (h : SobolevPath s b 1 m fun t x => f (t,x)) :
    SobolevPath s b 0 m (fun t x => f (t,x)) ∧
      SobolevPath s b 0 m fun t x => timeDerivative s b f (t,x) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := path_rate hsb hF
  refine ⟨⟨F,(path_zero_iff hsb.le).mpr h₁,he⟩,_,(path_zero_iff hsb.le).mpr h₂,fun t ht => ?_⟩
  have h₄ : ∀ᵐ x : X, HasDerivWithinAt (fun r => f (r,x)) (timeDerivative s b f (t,x))
      (Icc s b) t := .of_forall fun x => time_derivative hsb hf ht x
  exact class_derivative (f := fun r x => f (r,x)) (uniqueDiffOn_Icc hsb t ht) ht
    (linear_derivative (H.value m) (h₃ t ht)) he h₄

variable [MeasurableSpace V] [BorelSpace V]

/-- A continuous path in `H²` is a continuous path in `L^p` for `2 ≤ p ≤ ∞`. -/
theorem sobolev_lebesgue (hsb : s ≤ b) {g : ℝ → X → V} (h : SobolevPath s b 0 2 g)
    (hm : ∀ t ∈ Icc s b, Measurable (g t)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    LpPath (Icc s b) p volume g := by
  haveI : SecondCountableTopology V := secondCountable_of_proper
  obtain ⟨F,hF,he⟩ := h.power p hp
  exact (lpPath_iff hm).mpr ⟨F,he,(path_zero_iff hsb).mp hF⟩

/-- A continuous path in `H^m` is a continuous path in `L²`. -/
theorem sobolev_square {m : ℕ} (hsb : s ≤ b) {g : ℝ → X → V} (h : SobolevPath s b 0 m g)
    (hm : ∀ t ∈ Icc s b, Measurable (g t)) : LpPath (Icc s b) 2 volume g := by
  haveI : SecondCountableTopology V := secondCountable_of_proper
  haveI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨F,hF,he⟩ := h
  exact (lpPath_iff hm).mpr ⟨fun t => H.value m (F t),he,
    (H.value m).continuous.comp_continuousOn ((path_zero_iff hsb).mp hF)⟩

theorem classB_rate (hsb : s < b) {f : ChartPoint → V} (hf : ClassB s b f) :
    LpPath (Icc s b) ⊤ volume (fun t (x : X) => f (t,x)) ∧
      LpPath (Icc s b) ⊤ volume fun t (x : X) => timeDerivative s b f (t,x) :=
  bounded_rate hsb hf.bounded.smooth (bounded_first (hf.bounded.path 0))

omit [MeasurableSpace V] [BorelSpace V] in
theorem classH_rate (hsb : s < b) {f : ChartPoint → V} (hf : ClassH s b f) :
    SobolevPath s b 0 2 (fun t x => f (t,x)) ∧
      SobolevPath s b 0 2 fun t x => timeDerivative s b f (t,x) :=
  sobolev_rate hsb hf.smooth (sobolev_first (hf.path 2))

end Square

/-! ### Gradients of linear images -/

section Gradients

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A linear map acts on the components of a gradient. -/
def mapGradient (T : V →L[ℝ] W) : Gradient 3 V →L[ℝ] Gradient 3 W :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => W).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => T.comp (PiLp.proj 2 (fun _ : Fin 3 => V) p))

theorem gradient_linear (T : V →L[ℝ] W) {f : ChartPoint → V} (hf : ChartSmooth (window s b) f)
    {z : ChartPoint} (hz : z ∈ window s b) :
    spaceGradient (fun y => T (f y)) z = mapGradient T (spaceGradient f z) :=
  PiLp.ext fun p => partial_linear hf T hz p

end Gradients

end Curvature.Coulomb.TimeRecord
