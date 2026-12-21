import Curvature.WaveAtlas.WaveChart.Basic
import Curvature.WaveAtlas.Product.Clock

/-!
# Restriction at half the time width

For `st:a15-collar:wave`, the inclusion of open time intervals
acts as the identity on the time coordinate. Its product with
the spatial identity preserves the metric and the second form.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
open TopologicalSpace
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
open NormalFoliation (Data)
open Weighted (exterior)
local notation "R₁" => 𝓘(ℝ,ℝ)

namespace WaveChart

theorem sub (p : CollarParameters) : p.interval ≤ interval p.a :=
  Ioo_subset_Ioo (by linarith [p.a_mem.1] : -(2*p.a) ≤ -p.a)
    (by linarith [p.a_mem.1] : p.a ≤ 2*p.a)

theorem shrink_smooth (p : CollarParameters) :
    ContMDiffOn R₁ R₁ ∞ (fun t : interval p.a => p.restrictTime t.val)
      {t | t.val ∈ p.interval} := by
  intro t ht
  apply (ContMDiffWithinAt.subtypeVal_comp_iff p.interval _ _ _).mp
  have hh : ContMDiff R₁ R₁ ∞ (Subtype.val : interval p.a → ℝ) := contMDiff_subtype_val
  apply (hh t).contMDiffWithinAt.congr_of_mem _ ht
  intro s hs
  change (p.restrictTime s.val).val = s.val
  rw [CollarParameters.restrictTime,dif_pos (show s.val ∈ p.interval from hs)]

def timeMap (p : CollarParameters) :
    OpenPartialHomeomorph p.interval (interval p.a) where
  source := univ
  target := {t | t.val ∈ p.interval}
  toFun := Opens.inclusion (sub p)
  invFun := fun t => p.restrictTime t.val
  map_source' s _ := s.property
  map_target' _ _ := trivial
  left_inv' t _ := p.restrictTime_val t
  right_inv' t ht := by
    apply Subtype.ext
    change (p.restrictTime t.val).val = t.val
    rw [CollarParameters.restrictTime,dif_pos (show t.val ∈ p.interval from ht)]
  open_source := isOpen_univ
  open_target := p.interval.isOpen.preimage continuous_subtype_val
  continuousOn_toFun := (contMDiff_inclusion (I := R₁) (n := ∞) (sub p)).continuous.continuousOn
  continuousOn_invFun := (shrink_smooth p).continuousOn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold S ∞ Y]
    {p : CollarParameters}

def widen (p : CollarParameters) (Y : Type*) [TopologicalSpace Y] :
    OpenPartialHomeomorph (p.interval × Y) (OpenSlab p.a Y) :=
  (timeMap p).prod (OpenPartialHomeomorph.refl Y)

omit [ChartedSpace X Y] [IsManifold S ∞ Y] in
theorem widen_source (p : CollarParameters) : (widen p Y).source = univ :=
  univ_prod_univ

omit [IsManifold S ∞ Y] in
theorem widen_smooth : ContMDiff A₄ A₄ ∞ (widen p Y) := by
  have h₁ : ContMDiff R₁ R₁ ∞ (timeMap p) := contMDiff_inclusion (sub p)
  have h₂ : ContMDiff S S ∞ (id : Y → Y) := contMDiff_id
  rw [modelWithCornersSelf_prod]
  exact h₁.prodMap h₂

omit [IsManifold S ∞ Y] in
theorem widen_inverse :
    ContMDiffOn A₄ A₄ ∞ (widen p Y).symm (widen p Y).target := by
  have h₂ : ContMDiffOn S S ∞ (id : Y → Y) univ := contMDiffOn_id
  rw [modelWithCornersSelf_prod]
  exact (shrink_smooth p).prodMap h₂

theorem widen_deriv (q : p.interval × Y) :
    mfderiv A₄ A₄ (widen p Y) q = ContinuousLinearMap.id ℝ _ := by
  have hd := (widen_smooth q).mdifferentiableAt (by simp)
  have he : extChartAt A₄ (widen p Y q) ∘ (widen p Y) = (extChartAt A₄ q : p.interval × Y → ℝ × X) :=
    rfl
  have hc : MDifferentiableAt A₄ A₄ (extChartAt A₄ (widen p Y q)) (widen p Y q) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (n := ∞) (widen p Y q))
      (mem_chart_source (ℝ × X) _)).mdifferentiableAt (by simp)
  have h := mfderiv_comp q hc hd
  rw [he,mfderiv_extChartAt_self,mfderiv_extChartAt_self] at h
  exact h.symm

def restrict (p : CollarParameters) (d : Data (E := X) (interval p.a) Y) :
    Data (E := X) p.interval Y where
  interval := ordConnected_Ioo
  dimension := d.dimension
  n := d.n
  h := d.h
  positive t ht := d.positive t (sub p ht)
  riemannian t ht := d.riemannian t (sub p ht)
  lapse c hc := (d.lapse c hc).mono (fun _ hz => ⟨sub p hz.1,hz.2⟩)
  spatial c hc := (d.spatial c hc).mono (fun _ hz => ⟨sub p hz.1,hz.2⟩)

theorem transport (p : CollarParameters) (d : Data (E := X) (interval p.a) Y) :
    MetricTransport A₄ A₄ (restrict p d).metric d.metric (widen p Y) univ := by
  refine ⟨isOpen_univ,widen_smooth.contMDiffOn,rfl,fun q _ u v => ?_⟩
  rw [widen_deriv]
  rfl

theorem second_eq (p : CollarParameters) (d : Data (E := X) (interval p.a) Y)
    {r : ℝ} (hr : r ∈ p.interval) : (restrict p d).second r = d.second r := by
  let s : p.interval := ⟨r,hr⟩
  let t : interval p.a := ⟨r,sub p hr⟩
  funext x
  let c := chartAt X x
  have hc : c ∈ maximalAtlas S ∞ Y := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source X x
  have hy := c.map_source hx
  have hm : Curvature.Atlas.coefficients c ((restrict p d).second r) (c x) =
      Curvature.Atlas.coefficients c (d.second r) (c x) := by
    rw [(restrict p d).second_inChart s hc hr hy,d.second_inChart t hc t.property hy]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have h₁ := ((restrict p d).block s hc).metric_evolution (z := (r,c x)) ⟨hr,hy⟩ u v
    have h₂ := (d.block t hc).metric_evolution (z := (r,c x)) ⟨t.property,hy⟩ u v
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0)
      (d.positive _ t.property _).ne') (h₁.symm.trans h₂)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h := DFunLike.congr_fun (DFunLike.congr_fun hm (Curvature.Atlas.differential hc hx u))
    (Curvature.Atlas.differential hc hx v)
  rwa [Curvature.Atlas.coefficients_apply hc hx,Curvature.Atlas.coefficients_apply hc hx,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply] at h

end WaveChart
end Curvature.WaveAtlas
