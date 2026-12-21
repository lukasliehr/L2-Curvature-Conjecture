import Curvature.Einstein.State.Metric
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limit of the evolved metrics

For `st:fd029-3:iteration-limit`, bounded Sobolev evaluation gives
uniform convergence of all spatial jets of the states on the whole
slab. Integration preserves uniform convergence, with the initial
metric held fixed. Differentiating the limit on each spatial line
identifies its spatial rows without any integrability assumption on
the value of the metric itself.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.Limit

open Reduction (E State decode)
open Sobolev (axis MultiIndex)

variable {T t : ℝ} {K L : Region} {G : ℕ → Field E} {U : ℕ → Field State}
    {G₀ : Domain → E} {V : Field State}

local notation "I" => Icc (-T) T
local notation "D" => Set.prod (Icc (-T) T) (univ : Set Domain)

variable (hn : ∀ n, SmoothPath K L T (G n) (U n)) (h₀ : ∀ n, G n 0 = G₀)
    (hU : Curve (Icc (-T) T) 0 V)
    (hc : ∀ m, TendstoUniformlyOn (fun n => (hn n).smooth.atOrder m)
      (hU.atOrder m) atTop (Icc (-T) T))

include hn hU hc

theorem uniform_jets (α : MultiIndex 3) :
    TendstoUniformlyOn (fun n (p : ℝ × Domain) => jets α (U n) p.1 p.2)
      (fun (p : ℝ × Domain) => jets α V p.1 p.2) atTop D := by
  let m := (∑ i, α i) + 2
  let A := jetMap (V := State) α m le_rfl
  have H := A.uniformContinuous.comp_tendstoUniformlyOn (hc m)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp H ε hε] with n hn'
  intro p hp
  have he := (BoundedContinuousFunction.dist_coe_le_dist
    (f := A (hU.atOrder m p.1)) (g := A ((hn n).smooth.atOrder m p.1)) p.2).trans_lt
    (hn' p.1 hp.1)
  unfold A at he
  rwa [hU.jetMap_eq _ _ _ hp.1,(hn n).smooth.jetMap_eq _ _ _ hp.1] at he

theorem uniform_states :
    TendstoUniformlyOn (fun n (p : ℝ × Domain) => U n p.1 p.2) (fun (p : ℝ × Domain) => V p.1 p.2) atTop D := by
  simpa only [jets,Mixed.derivs_zero] using uniform_jets hn hU hc 0

theorem uniform_spatial (j : Fin 3) :
    TendstoUniformlyOn (fun n (p : ℝ × Domain) => spatial (U n) j p.1 p.2)
      (fun (p : ℝ × Domain) => spatial V j p.1 p.2) atTop D := by
  simpa only [jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit,Sobolev.directional,
    spatial] using uniform_jets hn hU hc (Mixed.unitIndex j)

include h₀

theorem uniform_metrics :
    TendstoUniformlyOn (fun n (p : ℝ × Domain) => G n p.1 p.2)
      (fun (p : ℝ × Domain) => evolveMetric G₀ V p.1 p.2) atTop D := by
  have hT := (hn 0).time
  have h0 := (hn 0).toStatePath.zero_mem
  have hV : Curve I 0 (velocity V) := hU.linear (Reduction.row 0)
  have he := (Reduction.row 0).uniformContinuous.comp_tendstoUniformlyOn
    (uniform_states hn hU hc)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he (ε/2) (by positivity)] with n hn'
  rintro ⟨s,x⟩ ⟨hs,_⟩
  have hsub := uIcc_subset_Icc h0 hs
  have hw : Curve I ⊤ (velocity (U n)) := (hn n).smooth.linear (Reduction.row 0)
  change dist (evolveMetric G₀ V s x) (G n s x) < ε
  rw [(hn n).integral s hs,h₀,dist_eq_norm,evolveMetric,evolveMetric,add_sub_add_left_eq_sub,
    primitive,primitive,← intervalIntegral.integral_sub
      (((hV.evaluate x).continuousOn.mono hsub).intervalIntegrable)
      (((hw.evaluate x).continuousOn.mono hsub).intervalIntegrable)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans_lt ?_
  · intro r hr
    rw [← dist_eq_norm]
    exact (hn' (r,x) ⟨hsub (uIoc_subset_uIcc hr),trivial⟩).le
  · rw [sub_zero]
    have hu : |s| ≤ 1 := (abs_le.mpr hs).trans (hn 0).cap
    exact (mul_le_of_le_one_right (by positivity) hu).trans_lt (half_lt_self hε)

theorem metric_closed {S : Set (Sym 4)} (hS : IsClosed S)
    (hv : ∀ n t, t ∈ I → ∀ x, decode (G n t x) ∈ S)
    (ht : t ∈ I) (x : Domain) : decode (evolveMetric G₀ V t x) ∈ S :=
  hS.mem_of_tendsto (decode.continuous.continuousAt.tendsto.comp
    ((uniform_metrics hn h₀ hU hc).tendsto_at (show (t,x) ∈ D from ⟨ht,trivial⟩)))
    (.of_forall fun n => hv n t ht x)

theorem metric_gradient (ht : t ∈ I) (x : Domain) :
    DifferentiableAt ℝ (evolveMetric G₀ V t) x ∧
      ∀ j, fderiv ℝ (evolveMetric G₀ V t) x (axis j) = Reduction.row j.succ (V t x) := by
  have hG₀ : ContDiff ℝ ∞ G₀ := h₀ 0 ▸ (hn 0).initial
  have hv : Curve I 0 (velocity V) := hU.linear (Reduction.row 0)
  have hd : DifferentiableAt ℝ (evolveMetric G₀ V t) x :=
    (hG₀.add ((hv.integral (hn 0).time).smooth ht)).differentiable (by simp) x
  refine ⟨hd,fun j => ?_⟩
  let ℓ := fun a : ℝ => x + a • axis j
  have hf : TendstoUniformly (fun n a => Reduction.row j.succ (U n t (ℓ a)))
      (fun a => Reduction.row j.succ (V t (ℓ a))) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have H := (Reduction.row j.succ).uniformContinuous.comp_tendstoUniformlyOn
      (uniform_states hn hU hc)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp H ε hε] with n hn'
    exact fun a => hn' (t,ℓ a) ⟨ht,trivial⟩
  have H := hasDerivAt_of_tendstoUniformly
    (f := fun n a => G n t (ℓ a)) (g := fun a => evolveMetric G₀ V t (ℓ a)) hf
    (.of_forall fun n a => by
      have ha : HasDerivAt ℓ (axis j) a := by
        simpa [ℓ] using ((hasDerivAt_id' a).smul_const (axis j)).const_add x
      obtain ⟨hm,hj⟩ := (hn n).gradient t ht (ℓ a)
      rw [← hj j]
      exact hm.hasFDerivAt.comp_hasDerivAt a ha)
    (fun a => (uniform_metrics hn h₀ hU hc).tendsto_at (show (t,ℓ a) ∈ D from ⟨ht,trivial⟩)) 0
  have he : ℓ 0 = x := by simp [ℓ]
  rw [← he] at hd
  have ha : HasDerivAt ℓ (axis j) 0 := by
    simpa [ℓ] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x
  have h := (hd.hasFDerivAt.comp_hasDerivAt 0 ha).unique H
  rwa [he] at h

theorem statePath : StatePath K L T (evolveMetric G₀ V) V := by
  have hG₀ : ContDiff ℝ ∞ G₀ := h₀ 0 ▸ (hn 0).initial
  have hv : Curve I 0 (velocity V) := hU.linear (Reduction.row 0)
  refine ⟨(hn 0).pair,(hn 0).time,(hn 0).cap,?_,?_,hU,?_,?_,fun _ => metric_gradient hn h₀ hU hc⟩
  · exact (hG₀.continuous.comp continuous_snd).continuousOn.add
      (hv.integral (hn 0).time).joint
  · exact fun _ ht => metric_closed hn h₀ hU hc L.compact.isClosed
      (fun n => (hn n).values) ht
  · rwa [evolveMetric_initial]
  · intro s _
    rw [evolveMetric_initial]

end Curvature.Einstein.Iteration.Limit
