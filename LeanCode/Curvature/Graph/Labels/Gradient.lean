import Curvature.Graph.Labels.Decay
import Curvature.Green.Comparison

/-!
# Height and first derivative estimates in working labels

Use the continuous representative in each chart. The global covector
estimate transfers both finite exponents by the same chart comparison.
For the pointwise gradient estimate the transition is taken from a
working label into any covering auxiliary chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted (vol)
open Weighted.Elliptic (JacobiData CoreAtlas target chart_ae)
open Sobolev (classicalGradient)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {v : Y → ℝ} {Λ δ : ℝ} {c : OpenPartialHomeomorph Y X}

def read (i : Index S) (v : Y → ℝ) := v ∘ (label S i).symm

theorem chart_smooth (hv : ContMDiff I 𝓘(ℝ,ℝ) 1 v) (hc : c ∈ maximalAtlas I ∞ Y) :
    ContDiffOn ℝ 1 (v ∘ c.symm) (target c) :=
  contMDiffOn_iff_contDiffOn.mp (hv.comp_contMDiffOn
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).of_le (by simp)))

theorem gradient_norm (f : X → ℝ) (x : X) :
    ‖classicalGradient f x‖ = ‖fderiv ℝ f x‖ := by
  have he : fderiv ℝ f x = innerSL ℝ (classicalGradient f x : X) :=
    Weighted.Elliptic.dual_eq fun _ => rfl
  rw [he,innerSL_apply_norm]

variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)

def gradCost (Λ : ℝ) (a : ℝ≥0∞) := ENNReal.ofReal (Λ ^ (1 / 2 + 3 / (2 * a.toReal))) *
  D.core.gradientBudget D.Λ hd a

def supCost (Λ : ℝ) := D.core.classicalBudget D.Λ hd * ENNReal.ofReal (Real.sqrt (D.Λ*Λ))

theorem gradCost_finite (Λ : ℝ) (a : ℝ≥0∞) : gradCost D hd Λ a < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (D.core.gradientBudget_finite D.Λ hd a)

theorem supCost_finite (Λ : ℝ) : supCost D hd Λ < ⊤ :=
  ENNReal.mul_lt_top (D.core.classicalBudget_finite D.Λ hd) ENNReal.ofReal_lt_top

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable [MeasurableSpace Y] [BorelSpace Y]
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ) (u : D.core.XSpace δ)

include hd d in
theorem representative :
    ∃! v : Y → ℝ, ContMDiff I 𝓘(ℝ,ℝ) 1 v ∧ v =ᵐ[volumeMeasure hg] D.core.reprX u := by
  obtain ⟨z,⟨hz,he,_⟩,_⟩ := d.atlas.classical_uniform hd (D.core.memX_repr u)
  exact ⟨z,⟨hz,he⟩,fun w hw => CoreAtlas.continuous_unique hw.1.continuous
    hz.continuous (hw.2.trans he.symm)⟩

include d hd in
theorem representative_bounds (hv : ContMDiff I 𝓘(ℝ,ℝ) 1 v)
    (he : v =ᵐ[volumeMeasure hg] D.core.reprX u) :
    D.core.height δ v ≤ D.core.lowBudget D.Λ hd * ‖u‖ₑ ∧
    d.atlas.cOneSize v ≤ D.core.classicalBudget D.Λ hd * ‖u‖ₑ := by
  obtain ⟨z,⟨hz,hez,hz',_⟩,_⟩ := (d.atlas.low_uniform hd (D.core.memX_repr u).1).2
  obtain ⟨w,⟨hw,hew,hw'⟩,_⟩ := d.atlas.classical_uniform hd (D.core.memX_repr u)
  have he₁ : z = v := CoreAtlas.continuous_unique hz hv.continuous (hez.trans he.symm)
  have he₂ : w = v := CoreAtlas.continuous_unique hw.continuous hv.continuous (hew.trans he.symm)
  subst z w
  rw [D.core.xNorm_eq u]
  exact ⟨(le_self_add.trans le_self_add).trans (hz'.trans (mul_le_mul_right le_self_add _)),hw'⟩

include hc d in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem transition_bound (i : Index S) (j : D.core.Index) {x : X}
    (hx : x ∈ (label S i).target) (hp : (label S i).symm x ∈ (D.core.chart j).source) :
    ‖fderiv ℝ (D.core.chart j ∘ (label S i).symm) x‖ ≤ Real.sqrt (D.Λ * Λ) := by
  obtain ⟨z,hi,rfl⟩ := (label S i).surjOn hx
  rw [(label S i).left_inv hi] at hp
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w => ?_
  have hb := ((comparison S hc i).bound _ (mem_image_of_mem _ hi) w).2
  rw [Atlas.coefficients_transition (label_atlas S i) hi (D.core.atlas j) hp] at hb
  have hl := ((d.comparison j).bound _ (mem_image_of_mem _ hp)
    (fderiv ℝ (D.core.chart j ∘ (label S i).symm) (label S i z) w)).1
  have hD := zero_lt_one.trans_le D.one
  have hΛ := zero_lt_one.trans_le hc.lower
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact (inv_mul_le_iff₀ hD).mp (hl.trans hb)

include hc d hd in
theorem gradient_sup (hv : ContMDiff I 𝓘(ℝ,ℝ) 1 v)
    (he : v =ᵐ[volumeMeasure hg] D.core.reprX u) (i : Index S) {x : X}
    (hx : x ∈ (label S i).target) :
    ‖classicalGradient (read S i v) x‖ₑ ≤ supCost D hd Λ * ‖u‖ₑ := by
  let c := label S i
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.core.cover_all.symm.subset (mem_univ (c.symm x)))
  let b := D.core.chart j
  have ht := b.map_source hj
  have hb : ‖fderiv ℝ (v ∘ b.symm) (b (c.symm x))‖ₑ ≤ D.core.classicalBudget D.Λ hd * ‖u‖ₑ :=
    by
      refine le_trans ?_ (le_add_self.trans (representative_bounds D hd d u hv he).2)
      refine le_iSup_of_le j ?_
      refine le_iSup_of_le (b (c.symm x)) ?_
      exact le_iSup_of_le ht le_rfl
  have heq : read S i v =ᶠ[𝓝 x] (v ∘ b.symm) ∘ (b ∘ c.symm) := by
    filter_upwards [(c.continuousAt_symm hx).eventually (b.open_source.eventually_mem hj)] with y hy
    exact (congrArg v (b.left_inv hy)).symm
  have ht' : DifferentiableAt ℝ (b ∘ c.symm) x :=
    ((Weighted.Elliptic.transition (label_atlas S i) (D.core.atlas j)).contDiffAt
      ((c.symm.trans b).open_source.mem_nhds ⟨hx,hj⟩)).differentiableAt (by simp)
  have hw := ((chart_smooth hv (D.core.atlas j)).contDiffAt
    (b.open_target.mem_nhds ht)).differentiableAt one_ne_zero
  rw [← ofReal_norm,gradient_norm,heq.fderiv_eq,fderiv_comp (f := b ∘ c.symm) x hw ht']
  refine (ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,supCost,mul_right_comm (D.core.classicalBudget D.Λ hd)]
  exact mul_le_mul' hb (ENNReal.ofReal_le_ofReal (transition_bound S D d hc i j hx hj))

include hc d hd in
theorem gradient_lp (hv : ContMDiff I 𝓘(ℝ,ℝ) 1 v)
    (he : v =ᵐ[volumeMeasure hg] D.core.reprX u) (i : Index S) (a : ℝ≥0∞)
    (ha : a ∈ ({3,4} : Set ℝ≥0∞)) :
    eLpNorm (classicalGradient (read S i v)) a (volume.restrict (label S i).target) ≤
      gradCost D hd Λ a * ‖u‖ₑ := by
  let c := label S i
  have hh : read S i v =ᵐ[volume.restrict c.target] D.core.reprX u ∘ c.symm :=
    (chart_ae hg (label_atlas S i) (P := fun y => v y = D.core.reprX u y)).mp (ae_restrict_of_ae he)
  have hu := (D.core.memX_repr u).1
  have hw := classical_weak (chart_smooth hv (label_atlas S i))
  have h₁ (j : Fin 3) := (hw.2 j).eq_of_source
    (D.core.differential_weak hu.1 (label_atlas S i) j) hh
  have h₂ : classicalGradient (read S i v) =ᵐ[volume.restrict c.target]
      Green.entries c (D.core.differential (D.core.reprX u)) :=
    (ae_all_iff.mpr h₁).mono fun _ hx => PiLp.ext hx
  have hb := ((comparison S hc i).covector_lp hg (label_atlas S i)
    c.open_source.measurableSet.nullMeasurableSet (D.core.differential (D.core.reprX u)) a).2
  rw [(label S i).image_source_eq_target] at hb
  rw [eLpNorm_congr_ae h₂,gradCost,mul_assoc,D.core.xNorm_eq]
  refine hb.trans (mul_le_mul_right ?_ _)
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (le_self_add.trans ((d.atlas.gradient_uniform hd hu a ha).trans (mul_le_mul_right le_self_add _)))

end Curvature.Graph.Labels
