import Curvature.LowReference.CoreData.Energy

/-!
# The selected cap estimates in the completed graph space

For step 2 of `st:fd180-2:core`. The extended second derivatives `D` and `D_g` of `Q h` are the
coordinate size and the geometric size of `Q h` as an element of the completed graph space. The
estimates of the selected cap map give the hypotheses of the cap graph lemma with the constant
`C_sel`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace Curvature.LowReference.CapCore

open Angular (Space)
open Initial.CauchyRows (Rows)
open Initial.EnergyComparison (Covariant D Dg Weak connection cost_empty first first_eq metricFirst
  metricFirst_eq metricSecond metricSecond_eq second second_eq weak_eq)
open Initial.EnergyMap (Estimates cost)
open Initial.Inversion (Data Seed)
open Initial.MetricCoefficients (oneNorm twoNorm)
open Initial.SelectedUnscaled (Q cF cF_pos cost_pos forward₂ reverse₂)
open Parabolic.Graph (Field)
open ProductSlab (CapBounds capFactor capFactor_pos capMap)
open Restart.Completed
open RicciCoordinates (field)
open Sobolev (Gradient HasWeakGradient axis)
open Strichartz.CapTrace (connection_form one_form twoNorm_congr two_form)

variable {g : Field} {θ : Ioc (0:ℝ) 1}

/-- The size `‖dv‖_{L²(g)}` in matrix form. -/
theorem sizeZ_matrix (hg : Initial.Inversion.Metric g) (v : HomOne) :
    sizeZ (field g) v = oneNorm g v.gradient := by
  rw [sizeZ,← one_form hg]
  refine congrArg (oneNorm g) (funext fun x => ?_)
  rw [differential,arr_cov]

/-- The covariant Hessian in matrix form. -/
theorem hessian_matrix (hg : Initial.Inversion.Metric g) (y : Graph θ) (x : Space) :
    arr₂ (leafHessian (field g) y x) =
      Graph.hessian y x - connection g (Graph.position y).gradient x := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  change leafHessian (field g) y x (axis i) (axis j) = Graph.hessian y x i j -
    Initial.MetricCoefficients.Gamma_mul g x ((Graph.position y).gradient x) i j
  have h := connection_form hg (differential (Graph.position y) x) x i j
  rw [differential,arr_cov] at h
  rw [h,leafHessian,covariant_entry,cov₂_axis,cov_axis]
  rfl

/-- The geometric size of an element of the completed graph space in matrix form. -/
theorem sizeTwo_matrix (hg : Initial.Inversion.Metric g) (y : Graph θ) : sizeTwo (field g) y =
    twoNorm g (⇑(Graph.hessian y) - connection g (Graph.position y).gradient) +
      oneNorm g (Graph.velocity y).gradient := by
  rw [sizeTwo,sizeZ_matrix hg,← two_form hg]
  exact congrArg (· + _) (congrArg (twoNorm g) (funext fun x => hessian_matrix hg y x))

section Second

variable {z : Energy} {y : Graph θ} (h₁ : Graph.position y = z.fst)
    (h₂ : (z.snd : Space → ℂ) =ᵐ[volume] (Graph.velocity y).value)
include h₁ h₂

omit h₁ in
theorem velocity_weak : Weak z.snd (Graph.velocity y).gradient := by
  have h := (Graph.velocity y).weak
  exact ⟨h.1.congr (ae_restrict_of_ae h₂.symm),fun j => (h.2 j).congr (ae_restrict_of_ae h₂.symm)
    .rfl⟩

/-- The extended coordinate size `D` is the coordinate size of the completed graph space. -/
theorem second_eq_graph : D z = ‖Graph.hessian y‖ₑ + ‖(Graph.velocity y).gradient‖ₑ := by
  have hh := hessian_weak (Graph.isHessian y)
  rw [h₁] at hh
  rw [D,second_eq hh,first_eq (velocity_weak h₂)]

/-- The extended geometric size `D_g`, when finite, is the geometric size `sizeTwo`. -/
theorem metric_eq_graph (hg : Initial.Inversion.Metric g) (hz : Dg g z < ⊤) :
    Dg g z = sizeTwo (field g) y := by
  have hh := hessian_weak (Graph.isHessian y)
  rw [h₁] at hh
  have hf : metricSecond g z.fst.gradient < ⊤ := le_self_add.trans_lt hz
  obtain ⟨T,hT⟩ : ∃ T, Covariant g z.fst.gradient T := by
    by_contra he
    rw [metricSecond,cost_empty _ he] at hf
    exact lt_irrefl _ hf
  rw [Dg,metricSecond_eq hT,metricFirst_eq g (velocity_weak h₂),sizeTwo_matrix hg,h₁]
  refine congrArg (· + _) (twoNorm_congr ?_)
  filter_upwards [weak_eq hh hT] with x hx
  rw [Pi.sub_apply,hx,Pi.add_apply,add_sub_cancel_right]

end Second

theorem enorm_real {V : Type*} [NormedAddCommGroup V] {c : ℝ} (hc : 0 ≤ c) (v : V) :
    ENNReal.ofReal (c * ‖v‖) = ENNReal.ofReal c * ‖v‖ₑ := by
  rw [ENNReal.ofReal_mul hc,ofReal_norm]

variable {gbar : Field} {u : Seed} {R₀ : ℝ} {d : Data g gbar u R₀} (r : Rows d 4)

/-- The four estimates of the selected cap map on `X¹` as a map into the completed graph space. -/
theorem interMap_bounds (hg : Initial.Inversion.Metric g) (hr : Estimates r)
    (θ : Ioc (0:ℝ) 1) : CapBounds (field g) (cost 4) (capMap (interMap θ r)) := by
  have hc : 0 ≤ cF * cost 4 := mul_nonneg cF_pos.le cost_pos.le
  have h₁ : (1:ℝ) ≤ cost 4 := by
    have h := Real.one_le_sqrt.mpr one_le_two
    rw [cost]
    linarith
  refine ⟨h₁,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [(interMap_parts θ r h).1,sizeZ_matrix hg]
    exact (Initial.SelectedUnscaled.gradient r hr (FIO.value h)).trans_eq
      (enorm_real hc _).symm
  · obtain ⟨p,v⟩ := interMap_parts θ r h
    have hD := (le_max_left _ _).trans (forward₂ r hr h)
    rw [second_eq_graph p v,← enorm_real hc,← ofReal_norm,← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hD
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (norm_nonneg _))).mp hD
  · obtain ⟨p,v⟩ := interMap_parts θ r h
    have hD := (le_max_right _ _).trans (forward₂ r hr h)
    rw [← enorm_real hc] at hD
    rw [← metric_eq_graph p v hg (hD.trans_lt ENNReal.ofReal_lt_top)]
    exact hD
  · obtain ⟨p,v⟩ := interMap_parts θ r h
    have hD := (le_max_right _ _).trans (forward₂ r hr h)
    rw [← enorm_real hc] at hD
    rw [← metric_eq_graph p v hg (hD.trans_lt ENNReal.ofReal_lt_top),ofReal_norm]
    exact reverse₂ r hr h

end Curvature.LowReference.CapCore
