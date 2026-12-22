import Curvature.Optical.Bootstrap.Energy.Parts
import Curvature.Optical.Massive.Blocks.Plane
import Curvature.Optical.Massive.Setting

/-!
# Smooth fields on the full Hodge setting

The weak spatial tests for smooth lists only require local regularity.
Here the connection coefficients are evaluated directly on the
given frame. In particular the fourth norm of the time supremum
of the connection is never assumed.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real Distributions
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Inputs

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace SlabField Slab Smooth frameGradient basis)
open Planar (Base strip)
open Bootstrap.Energy (test_integrable adjoint_zero area_integral)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) {r : ℕ}

local notation "V₁" => Hodge.Components ℝ r
local notation "W₁" => Hodge.Gradient ℝ r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem christoffel : ContDiffOn ℝ ∞
    (fun z : Base => Chart.christoffel (fun x => H.γ (z.1,x)) z.2) (strip s) := by
  have hd := Slab.spatial (f := fun t x => H.γ (t,x)) H.time.1 H.γ_smooth
  have hi : ContDiffOn ℝ ∞ (fun z : Base => (H.γ z).inverse) (strip s) := by
    intro z hz
    have he : ContDiffAt ℝ ∞ (fun B : Chart.Form X => B.inverse) (H.γ z) :=
      (Chart.Form.invertible_of_injective (B := H.γ z) ((H.γ_metric hz.1).nondegenerate z.2)).contDiffAt_map_inverse
    exact he.comp_contDiffWithinAt z (H.γ_smooth z hz)
  have hc : ContDiffOn ℝ ∞ (fun z : Base =>
      Chart.koszul (fderiv ℝ (fun x => H.γ (z.1,x)) z.2)) (strip s) := by
    refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v =>
      contDiffOn_clm_apply.mpr fun w => ?_
    simp only [Chart.koszul_apply]
    have h (u v w : X) := ((hd.clm_apply (contDiffOn_const (c := u))).clm_apply
      (contDiffOn_const (c := v))).clm_apply (contDiffOn_const (c := w))
    exact contDiffOn_const.mul (((h u v w).add (h v u w)).sub (h w u v))
  exact ((ContinuousLinearMap.compL ℝ X (X →L[ℝ] ℝ) X).contDiff.comp_contDiffOn hi).clm_comp hc

def connection (i j k : Fin 2) (z : Base) :=
  H.γ z (fderiv ℝ (fun y => H.e z.1 y k) z.2 (H.e z.1 z.2 i) +
    Chart.christoffel (fun x => H.γ (z.1,x)) z.2 (H.e z.1 z.2 i) (H.e z.1 z.2 k))
      (H.e z.1 z.2 j)

theorem connection_smooth (i j k : Fin 2) :
    ContDiffOn ℝ ∞ (connection H i j k) (strip s) := by
  have he := H.parallel.smooth
  have hd := Slab.spatial (f := fun t x => H.e t x k) H.time.1 (he k)
  exact (H.γ_smooth.clm_apply ((hd.clm_apply (he i)).add
    (((christoffel H).clm_apply (he i)).clm_apply (he k)))).clm_apply (he j)

theorem connection_eq (ht : t ∈ Icc 0 s) (x : X) (i j k : Fin 2) :
    connection H i j k (t,x) = H.omega ht i j k x :=
  (atTime H ⟨t,ht⟩).omega_cov x (H.axis t i) j k

def row (u : Base → V₁) (i : Fin 2) (z : Base) :=
  fderiv ℝ (fun x => u (z.1,x)) z.2 (H.e z.1 z.2 i) -
    Hodge.Components.action (fun j k => connection H i j k z) (u z)

theorem row_smooth {u : Base → V₁} (hu : ContDiffOn ℝ ∞ u (strip s)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (row H u i) (strip s) := by
  have hd := Slab.spatial (f := fun t x => u (t,x)) H.time.1 hu
  refine (hd.clm_apply (H.parallel.smooth i)).sub ?_
  refine (contDiffOn_piLp 2).mpr fun w => ?_
  simp only [Hodge.Components.action_apply]
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    (connection_smooth H _ _ _).smul ((contDiffOn_piLp 2).mp hu _)

def grad (u : Base → V₁) (z : Base) : W₁ := WithLp.toLp 2 fun i => row H u i z

theorem grad_smooth {u : Base → V₁} (hu : ContDiffOn ℝ ∞ u (strip s)) :
    ContDiffOn ℝ ∞ (grad H u) (strip s) :=
  (contDiffOn_piLp 2).mpr (row_smooth H hu)

theorem row_eq (u : Base → V₁) (ht : t ∈ Icc 0 s) (x : X) (i : Fin 2) :
    row H u i (t,x) = H.conn ht (fun y => u (t,y)) x i := by
  simp only [row,connection_eq H ht,Hodge.Setting.conn]

theorem grad_eq (u : Base → V₁) (ht : t ∈ Icc 0 s) (x : X) :
    grad H u (t,x) = H.grad ht (fun y => u (t,y)) x :=
  PiLp.ext fun i => row_eq H u ht x i

theorem adjoint_continuous {Z : Base → W₁} (hZ : ContDiff ℝ ∞ Z) :
    ContinuousOn (H.slabAdjoint Z) (strip s) := by
  have hh (i : Fin 2) := (contDiffOn_piLp 2).mp (hZ.contDiffOn (s := strip s)) i
  refine ((ContDiffOn.sum (s := Finset.univ) fun i _ => (row_smooth H (hh i) i).sub
    (ContDiffOn.sum (s := Finset.univ) fun j _ => (connection_smooth H i j i).smul (hh j))).neg).continuousOn.congr ?_
  rintro ⟨t,x⟩ hz
  rw [H.slabAdjoint_eq Z hz.1,H.negTrace_eq]
  simp only [row_eq H _ hz.1,Pi.smul_apply',connection_eq H hz.1]

theorem weak_space {u : Base → V₁} (hu : ContDiffOn ℝ ∞ u (strip s)) :
    H.WeakGradient u (grad H u) := by
  intro Z
  have ha : Integrable (fun z => H.J z • ⟪Z z, grad H u z⟫_ℝ) (slab s) := by
    refine test_integrable (Z := Z) (H.J_smooth.continuousOn.smul
      (Z.contDiff.continuous.continuousOn.inner (grad_smooth H hu).continuousOn)) ?_
    intro z _ hz
    rw [image_eq_zero_of_notMem_tsupport hz,inner_zero_left,smul_zero]
  have hb : Integrable (fun z => H.J z • ⟪H.slabAdjoint Z z,u z⟫_ℝ) (slab s) := by
    refine test_integrable (Z := Z) (H.J_smooth.continuousOn.smul
      ((adjoint_continuous H Z.contDiff).inner hu.continuousOn)) ?_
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
  simpa only [grad_eq H u ht,H.slabAdjoint_eq Z (z := (t,_)) ht] using hh

end Curvature.Optical.Massive.FaceTraces.Inputs
