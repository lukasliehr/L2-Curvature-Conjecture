import Curvature.Einstein.State.Limit.Metric
import Curvature.Einstein.State.Limit.Equation.FTC

/-!
# Limit of the frozen equations

For `st:fd029-3:iteration-limit`, evaluate the state and its spatial
derivatives at a fixed point while time varies. The convergent inputs
give the same limit for the normalized right-hand side along moving
times. Compactness upgrades this to uniform convergence on the closed
interval. The time primitive then gives the equation on both caps too.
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

private theorem spatial_continuous {k : ℕ∞} {u : Field State} (hu : Curve I k u)
    (j : Fin 3) (x : Domain) : ContinuousOn (fun s => spatial u j s x) I := by
  obtain ⟨w,hw,he⟩ := hu.boundedJets.bounded (Mixed.unitIndex j)
  have hc := (BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ State) →L[ℝ] State).continuous
  apply (hc.comp_continuousOn hw.continuousOn).congr
  intro t ht
  change _ = w t x
  rw [he t ht]
  simp only [spatial,jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit,Sobolev.directional]

private theorem rhs_continuous {M : Field E} {W Y : Field State}
    (h : StatePath K L T M W) {k : ℕ∞} (hy : Curve I k Y) (x : Domain) :
    ContinuousOn (fun s => rhs M W Y s x) I := by
  have hm : ContinuousOn (fun s => M s x) I :=
    h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs,trivial⟩)
  have hv : MapsTo (fun s => M s x) I Reduction.domain :=
    fun s hs => Reduction.mem_domain (h.values s hs x)
  have hw := (h.state.evaluate x).continuousOn
  have hb := (Reduction.B_smooth.continuousOn.comp hm hv).clm_apply hw
  exact (hb.clm_apply hw).sub (continuousOn_finsetSum _ fun j _ =>
    ((Reduction.P_smooth j).continuousOn.comp hm hv).clm_apply (spatial_continuous hy j x))

private theorem moving_limit {W : Type*} [NormedAddCommGroup W]
    {f : ℕ → Field W} {v : Field W} {x : Domain} (ht : t ∈ I)
    (h : TendstoUniformlyOn (fun n (p : ℝ × Domain) => f n p.1 p.2)
      (fun p => v p.1 p.2) atTop D)
    (hv : ContinuousOn (fun s => v s x) I)
    {k : ℕ × ℝ → ℕ} (hk : Tendsto k (atTop ×ˢ 𝓝[I] t) atTop) :
    Tendsto (fun p => f (k p) p.2 x) (atTop ×ˢ 𝓝[I] t) (𝓝 (v t x)) := by
  have hu : TendstoUniformlyOn (fun p s => f (k p) s x) (fun s => v s x)
      (atTop ×ˢ 𝓝[I] t) I := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact (hk.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)).mono
      fun _ H s hs => H (s,x) ⟨hs,trivial⟩
  exact hu.tendsto_comp (hv t ht) tendsto_snd

private theorem app_limit {R W Z : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter Z}
    {f : Z → R →L[ℝ] W} {u : Z → R} {A : R →L[ℝ] W} {x : R}
    (hf : Tendsto f l (𝓝 A)) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => f i (u i)) l (𝓝 (A x)) := by
  have hc : Continuous (fun p : (R →L[ℝ] W) × R => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp (hf.prodMk_nhds hu)

include hn h₀ hU hc

theorem uniform_rhs (x : Domain) :
    TendstoUniformlyOn (fun n s => rhs (G n) (U n) (U (n+1)) s x)
      (fun s => rhs (evolveMetric G₀ V) V V s x) atTop I := by
  let M := evolveMetric G₀ V
  have hM := statePath hn h₀ hU hc
  have hm : ContinuousOn (fun s => M s x) I :=
    hM.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs,trivial⟩)
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_filter]
  intro s hs
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[I] s
  have hG : Tendsto (fun p : ℕ × ℝ => G p.1 p.2 x) l (𝓝 (M s x)) :=
    moving_limit hs (uniform_metrics hn h₀ hU hc) hm tendsto_fst
  have hv : Tendsto (fun p : ℕ × ℝ => U p.1 p.2 x) l (𝓝 (V s x)) :=
    moving_limit hs (uniform_states hn hU hc) (hU.evaluate x).continuousOn tendsto_fst
  have hd (j : Fin 3) : Tendsto (fun p : ℕ × ℝ => spatial (U (p.1+1)) j p.2 x)
      l (𝓝 (spatial V j s x)) :=
    moving_limit (f := fun n => spatial (U n) j) (v := spatial V j)
      hs (uniform_spatial hn hU hc j) (spatial_continuous hU j x)
      ((tendsto_add_atTop_nat 1).comp tendsto_fst)
  have hdom := Reduction.domain_open.mem_nhds (Reduction.mem_domain (hM.values s hs x))
  have hb := Reduction.B_smooth.continuousOn.continuousAt hdom
  have hterm : Tendsto (fun p : ℕ × ℝ => rhs (G p.1) (U p.1) (U (p.1+1)) p.2 x)
      l (𝓝 (rhs M V V s x)) := by
    refine (app_limit (app_limit (hb.tendsto.comp hG) hv) hv).sub ?_
    exact tendsto_finsetSum Finset.univ fun j _ => app_limit
      (((Reduction.P_smooth j).continuousOn.continuousAt hdom).tendsto.comp hG) (hd j)
  have hr : Tendsto (fun p : ℕ × ℝ => rhs M V V p.2 x) l (𝓝 (rhs M V V s x)) :=
    (rhs_continuous hM hU x s hs).tendsto.comp tendsto_snd
  have hd' := hr.dist hterm
  rw [dist_self] at hd'
  exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => hd'.eventually (gt_mem_nhds hε)

theorem solves (he : ∀ n, Solves T (G n) (U n) (U (n+1))) :
    Solves T (evolveMetric G₀ V) V V := by
  intro t ht x
  exact evolution_limit (u := fun n s => U (n+1) s x) (v := fun s => V s x)
    (hn 0).time (fun n => rhs_continuous (hn n).toStatePath (hn (n+1)).smooth x)
    (fun n s hs => he n s hs x)
    (fun s hs => ((uniform_states hn hU hc).tendsto_at
      (show (s,x) ∈ D from ⟨hs,trivial⟩)).comp (tendsto_add_atTop_nat 1))
    (uniform_rhs hn h₀ hU hc x) ht

end Curvature.Einstein.Iteration.Limit
