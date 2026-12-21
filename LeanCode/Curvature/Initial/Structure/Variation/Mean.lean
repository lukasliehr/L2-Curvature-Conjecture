import Curvature.Initial.Structure.Variation.Normal

/-!
# Mean curvature of the smooth level family

Lemma 49.12 (`st:initial-angular:C-lemma`). Trace the shape operator using a
fixed ambient basis while the normal varies.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Variation

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {J : Set ℝ} {u : M × ℝ → ℝ}
    {p : M} {t : ℝ} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "L" => 𝓘(ℝ,ℝ)

open Atlas
variable (D : Family g U J u)

theorem Family.shape_smooth (hp : p ∈ U) (ht : t ∈ J) (v : TangentSpace I p) :
    ∃ B : ℝ → TangentSpace I p, ContDiffAt ℝ ∞ B t ∧
      ∀ s, ∀ hs : s ∈ J, B s = (D.data hs).shape p v := by
  let c := chartAt V p
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hx := mem_chart_source V p
  have hm : (c p,t) ∈ region c U J := ⟨⟨c.map_source hx,by
    change c.symm (c p) ∈ U
    rwa [c.left_inv hx]⟩,ht⟩
  let e := differential hc hx
  let Y := fun s => normal g (slice u s)
  let A := fun s => fderiv ℝ (vectorCoords c (Y s)) (c p)
  have hs : ContDiffAt ℝ ∞ (fun s : ℝ => (c p,s)) t :=
    contDiffAt_const.prodMk contDiffAt_id
  have ha : ContDiffAt ℝ ∞ A t :=
    ((space_derivative (D.region_open c) (D.chart_normal hc)).contDiffAt
      ((D.region_open c).mem_nhds hm)).comp t hs
  have hn := D.normal_smooth hp ht
  let W := fun s => e (proj g (slice u s) p v)
  have hw : ContDiffAt ℝ ∞ W t := by
    have hh := ((g p).flip v).contDiff.contDiffAt.comp t hn
    exact e.contDiff.contDiffAt.comp t (contDiffAt_const.sub (hh.smul hn))
  let C := Chart.christoffel (coefficients c g) (c p)
  refine ⟨fun s => e.symm (A s (W s) + C (W s) (e (Y s p))),
    e.symm.contDiff.contDiffAt.comp t ((ha.clm_apply hw).add
      ((C.contDiff.contDiffAt.comp t hw).clm_apply (e.contDiff.contDiffAt.comp t hn))),?_⟩
  intro s hJ
  have hd := ((D.data hJ).smooth_normal.contMDiffAt (D.spatial.mem_nhds hp)).mdifferentiableAt
    (by simp)
  apply e.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,(D.data hJ).shape_eq hp]
  exact (D.metric.toSmoothMetric.vectorDerivative_inChart hc hx hd _).symm

theorem Family.mean_smooth (hp : p ∈ U) (ht : t ∈ J) : ContDiffAt ℝ ∞ (D.H p) t := by
  letI : T2Space (TangentSpace I p) := inferInstanceAs (T2Space V)
  letI := tangent_finite I p
  let b := finBasis ℝ (TangentSpace I p)
  choose B hB he using D.shape_smooth hp ht
  have hc : ContDiffAt ℝ ∞ (fun s => ∑ i, b.coord i (B (b i) s)) t :=
    ContDiffAt.sum fun i _ =>
      (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp t (hB (b i))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [D.time.mem_nhds ht] with s hs
  rw [D.H_eq hs,Data.mean,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by
    rw [he _ s hs,Matrix.diag_apply,LinearMap.toMatrix_apply,Basis.coord_apply]

end Curvature.Initial.LocalLevels.Variation
