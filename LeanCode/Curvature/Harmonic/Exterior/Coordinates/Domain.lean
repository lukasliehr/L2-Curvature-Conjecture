import Curvature.Analysis.GlobalInverse
import Curvature.Harmonic.MetricChange.Geometry
import Curvature.Harmonic.GluedMetric.Charts
import Curvature.Green.EndCores

/-!
# Restrict the global correction to a full exterior

For `st:a3-harmonic-end:coordinates` the source of the Euclidean
coordinate change is the preimage of the exterior of radius 3L.
The two inclusions for this preimage both matter. The inner bound
gives agreement with the original fields, and the outer bound gives
compactness of the discarded part of the end.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorCoordinates

open Weighted (MemWeighted Region exterior weight weight_pos)
open MetricChange (jac changed)
open Green (endCap endTail)

structure Change (L : ℝ) (v : X → X) (χ : OpenPartialHomeomorph X X) : Prop where
  large : 4 ≤ L
  smooth : ContDiff ℝ ∞ v
  agree : EqOn (id + v) χ χ.source
  inverse : ContDiffOn ℝ ∞ χ.symm χ.target
  target : χ.target = (exterior (3*L) : Set X)
  outside : χ.source ⊆ exterior (2*L)
  contains : (exterior (2*(3*L)) : Set X) ⊆ χ.source
  determinant : ∀ x, |(fderiv ℝ (id+v) x).det| ≤ (1+1/2)^3
  weights : ∀ x, 2⁻¹ * weight x ≤ weight (x + v x) ∧ weight (x + v x) ≤ 2 * weight x

variable {L : ℝ} {v : X → X} {χ : OpenPartialHomeomorph X X}

private theorem weight_bounds {x y : X} (h₁ : (1-1/2) * ‖x‖ ≤ ‖y‖)
    (h₂ : ‖y‖ ≤ (1+1/2) * ‖x‖) :
    2⁻¹ * weight x ≤ weight y ∧ weight y ≤ 2 * weight x := by
  have he (z : X) : weight z ^ 2 = 1 + ‖z‖^2 := Real.sq_sqrt (by positivity)
  constructor
  · apply le_of_sq_le_sq _ (weight_pos y).le
    rw [mul_pow,he,he]
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ (1-1/2) * ‖x‖) h₁ 2]
  · apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (weight_pos x).le)
    rw [mul_pow,he,he]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,sq_nonneg ‖x‖]

private def restrictInverse (V : Region) (F Q : X → X)
    (hl : Function.LeftInverse Q F) (hr : Function.RightInverse Q F)
    (hF : Continuous F) (hQ : Continuous Q) : OpenPartialHomeomorph X X where
  toFun := F
  invFun := Q
  source := F ⁻¹' (V : Set X)
  target := V
  map_source' := fun _ h => h
  map_target' := fun y hy => show F (Q y) ∈ (V : Set X) by rwa [hr y]
  left_inv' := fun x _ => hl x
  right_inv' := fun y _ => hr y
  continuousOn_toFun := hF.continuousOn
  continuousOn_invFun := hQ.continuousOn
  open_source := V.isOpen.preimage hF
  open_target := V.isOpen

private theorem change_of_inverse (hL : 4 ≤ L) (hv : ContDiff ℝ ∞ v) (Q : X → X)
    (hl : Function.LeftInverse Q (id+v)) (hr : Function.RightInverse Q (id+v))
    (hs : ContDiff ℝ ∞ Q)
    (hn : ∀ x, (1-1/2) * ‖x‖ ≤ ‖x + v x‖ ∧ ‖x + v x‖ ≤ (1+1/2) * ‖x‖)
    (hd : ∀ x, |(fderiv ℝ (id+v) x).det| ≤ (1+1/2)^3) :
    ∃ χ : OpenPartialHomeomorph X X, Change L v χ := by
  let χ := restrictInverse (exterior (3*L)) (id+v) Q hl hr
    (continuous_id.add hv.continuous) hs.continuous
  refine ⟨χ,hL,hv,fun _ _ => rfl,hs.contDiffOn,rfl,?_,?_,hd,
    fun x => weight_bounds (hn x).1 (hn x).2⟩
  · intro x hx
    change 3*L < ‖x + v x‖ at hx
    change 2*L < ‖x‖
    linarith [(hn x).2]
  · intro x hx
    change 2*(3*L) < ‖x‖ at hx
    change 3*L < ‖x + v x‖
    linarith [(hn x).1]

theorem change_exists (hL : 4 ≤ L) (hv : ContDiff ℝ ∞ v) (hz : v 0 = 0)
    (hb : ∀ x, ‖jac v x‖ ≤ 1/4) :
    ∃ χ : OpenPartialHomeomorph X X, Change L v χ := by
  have hd (x) : ‖fderiv ℝ v x‖ ≤ 1/2 := by
    rw [← MetricChange.operator_jac]
    exact ((opNorm_le_frobenius _).trans (hb x)).trans (by norm_num)
  obtain ⟨Q,hl,hr,hs,hdist,hdet,_⟩ := global_inverse hv (by norm_num) (by norm_num) hd
  have hn (x) := hdist x 0
  simp only [hz,add_zero,sub_zero] at hn
  exact change_of_inverse hL hv Q hl hr hs hn (fun x => (hdet x).2.2)

local notation "I" => 𝓘(ℝ, X)

namespace Change

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (h : Change L v χ) (c : EndChart M)

include h

theorem source : χ.source ⊆ c.chart.target := by
  rw [c.target]
  exact fun _ hx => (show (1:ℝ) ≤ 2*L by linarith [h.large]).trans_lt (h.outside hx)

theorem chart_target : (c.chart.trans χ).target = (exterior (3*L) : Set X) := by
  refine Eq.trans ?_ h.target
  exact inter_eq_left.mpr fun _ hy => h.source c (χ.map_target hy)

theorem chart_atlas [IsManifold I ∞ M] : c.chart.trans χ ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  have hc : ContDiffOn ℝ ∞ χ χ.source :=
    (contDiff_id.add h.smooth).contDiffOn.congr h.agree.symm
  exact ⟨(contMDiffOn_iff_contDiffOn.mpr hc).comp
    ((contMDiffOn_of_mem_maximalAtlas c.atlas).mono fun _ hp => hp.1) (fun _ hp => hp.2),
    (contMDiffOn_symm_of_mem_maximalAtlas c.atlas).comp
      ((contMDiffOn_iff_contDiffOn.mpr h.inverse).mono fun _ hy => hy.1) (fun _ hy => hy.2)⟩

theorem compact [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (hc : hg.LengthComplete)
    (hm : MemWeighted (exterior 1) 2 (-1/2) (c.metricArray g)) :
    IsCompact (c.chart.trans χ).sourceᶜ := by
  have hr : 1 < 2*(3*L) := by linarith [h.large]
  have hk := (Green.endChart_cores c hg hc hm hr).1
  apply hk.of_isClosed_subset (c.chart.trans χ).open_source.isClosed_compl
  exact fun p hp he => hp ⟨he.1,h.contains he.2⟩

/-- Identify the actual transition on the overlap, including a neighbourhood
of every point where a differential will be taken. -/
theorem transition {x : X} (hx : x ∈ χ.source) :
    (c.chart.trans χ) ∘ c.chart.symm =ᶠ[𝓝 x] id + v := by
  filter_upwards [χ.open_source.mem_nhds hx] with y hy
  change χ (c.chart (c.chart.symm y)) = _
  rw [c.chart.right_inv (h.source c hy),h.agree hy]

/-- Covariant transformation in both slots for any bilinear field. -/
theorem matrix [IsManifold I ∞ M] (k : BilinearField I M) {x : X} (hx : x ∈ χ.source) :
    metricMatrix (c.chart.trans χ) k (x+v x) =
      ((jac (id+v) x)⁻¹)ᵀ * metricMatrix c.chart k x * (jac (id+v) x)⁻¹ := by
  let z := c.chart.trans χ
  let p := c.chart.symm x
  have hx' : c.chart p = x := c.chart.right_inv (h.source c hx)
  have hp : p ∈ c.chart.source := c.chart.map_target (h.source c hx)
  have hp' : p ∈ z.source := ⟨hp,by change c.chart p ∈ χ.source; rwa [hx']⟩
  have he : z p = x+v x := by
    change χ (c.chart p) = _
    rw [hx',← h.agree hx]
    rfl
  have hi := reverse_transition c.atlas (h.chart_atlas c) hp hp'
  rw [hx',(h.transition c hx).fderiv_eq] at hi
  have hj : jac (c.chart ∘ z.symm) (z p) = (jac (id+v) x)⁻¹ := by
    rw [Matrix.inv_eq_right_inv (MetricChange.jac_right_inverse hi.1),hi.2]
    rfl
  rw [← he,metricMatrix_changed c.atlas (h.chart_atlas c) k (z.map_source hp')
    (by rwa [z.left_inv hp']),changed,hj,Function.comp_apply,z.left_inv hp',hx']

end Change
end Curvature.Harmonic.ExteriorCoordinates
