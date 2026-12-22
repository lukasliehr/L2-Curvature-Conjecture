import Curvature.Optical.Bootstrap.Energy.Regular

/-!
# The classical spatial derivative passes the weak tests

For `st:fd112-2:frame`, compact spacetime tests permit slice
integration by parts even before any global energy is known.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real Distributions
noncomputable section

namespace Curvature.Optical.Bootstrap.Energy

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace SlabField Slab Smooth frameGradient basis)
open Hodge (Components Gradient)
open Planar (Base strip)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t K : ℝ} (H : Hodge.Setting s E M) (P : Planar.Geometry K s)
    (hγ : ∀ z ∈ strip s, (P.P z.1).g z.2 = H.γ z)
    (he : ∀ z ∈ strip s, P.e z.1 z.2 = H.e z.1 z.2)
    {r : ℕ}

local notation "V" => Hodge.Components ℝ r
local notation "W" => Hodge.Gradient ℝ r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem test_integrable {Z : 𝓓(openSlab s,W)} {u : Base → ℝ}
    (hu : ContinuousOn u (strip s)) (hz : ∀ z ∈ strip s, z ∉ tsupport Z → u z = 0) :
    Integrable u (slab s) := by
  have hh : tsupport Z ⊆ strip s := Z.tsupport_subset.trans Planar.open_subset
  have hk : IsCompact (tsupport Z) := Z.hasCompactSupport
  have hi := (hu.mono hh).integrableOn_compact (μ := volume) hk
  rw [Sharp.slab_closed]
  change IntegrableOn u (strip s) volume
  rw [← integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
  refine ((integrable_indicator_iff hk.measurableSet).mpr hi).congr (.of_forall fun z => ?_)
  by_cases hm : z ∈ tsupport Z
  · rw [indicator_of_mem hm,indicator_of_mem (hh hm)]
  rw [indicator_of_notMem hm]
  by_cases h : z ∈ strip s
  · rw [indicator_of_mem h,hz z h hm]
  rw [indicator_of_notMem h]

theorem adjoint_zero (Z : Base → W) {z : Base} (hz : z ∈ strip s) (hm : z ∉ tsupport Z) :
    H.slabAdjoint Z z = 0 := by
  have he : Z =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hm
  have ha : (fun y => Z (z.1,y)) =ᶠ[𝓝 z.2] 0 := he.comp_tendsto
    (continuous_const.prodMk continuous_id).continuousAt
  rw [H.slabAdjoint_eq Z hz.1,Hodge.Setting.negTrace,Finset.sum_eq_zero,neg_zero]
  intro i _
  have hi : (fun y => Z (z.1,y) i) =ᶠ[𝓝 z.2] fun _ => 0 :=
    ha.mono fun y hy => congrArg (fun w : W => w i) hy
  rw [Hodge.Setting.conn,hi.fderiv_eq,hi.eq_of_nhds,fderiv_const_apply,zero_apply,
    Hodge.Components.action_zero,sub_zero,smul_zero,add_zero]

theorem area_integral (ht : t ∈ Icc 0 s) (g : X → ℝ) :
    (∫ x, g x ∂H.area t) = ∫ x, H.J (t,x) • g x := by
  have hc : Continuous (fun x => H.J (t,x)) := continuousOn_univ.mp
    (H.J_smooth.continuousOn.comp (f := fun x => (t,x))
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ClosedData.mem ht)
  rw [Hodge.Geometry.area,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (H.J_pos (ClosedData.mem ht)).le]

include hγ he

theorem weak_space {u : Base → V} (hu : ContDiffOn ℝ ∞ u (strip s)) :
    H.WeakGradient u (grad P u) := by
  intro Z
  have ha : Integrable (fun z => H.J z • ⟪Z z, grad P u z⟫_ℝ) (slab s) := by
    refine test_integrable (Z := Z) (H.J_smooth.continuousOn.smul
      (Z.contDiff.continuous.continuousOn.inner (grad_smooth P hu).continuousOn)) ?_
    intro z _ hz
    rw [image_eq_zero_of_notMem_tsupport hz,inner_zero_left,smul_zero]
  have hb : Integrable (fun z => H.J z • ⟪H.slabAdjoint Z z,u z⟫_ℝ) (slab s) := by
    refine test_integrable (Z := Z) (H.J_smooth.continuousOn.smul
      ((slabAdjoint_continuous H P hγ he Z.contDiff).inner hu.continuousOn)) ?_
    intro z hz hm
    rw [adjoint_zero H Z hz hm,inner_zero_left,smul_zero]
  refine ⟨ha,hb,?_⟩
  rw [slab,integral_prod _ ha,integral_prod _ hb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hut : ContDiff ℝ ∞ (fun x => u (t,x)) := contDiffOn_univ.mp
    (hu.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)
  have hZ : ContDiff ℝ ∞ (fun x => Z (t,x)) := Z.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hk : HasCompactSupport (fun x => Z (t,x)) :=
    HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport Z) from Z.hasCompactSupport).image continuous_snd)
      (fun x hx => ⟨(t,x),subset_tsupport _ hx,rfl⟩)
  have hh := H.parts ht hut hZ hk
  rw [area_integral H ht,area_integral H ht] at hh
  simpa only [grad_eq H P hγ he u ht,H.slabAdjoint_eq Z (z := (t,_)) ht] using hh

end Curvature.Optical.Bootstrap.Energy
