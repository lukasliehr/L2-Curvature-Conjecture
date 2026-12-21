import Curvature.Graph.Jacobi.Initial
import Curvature.Graph.Jacobi.Slope
import Curvature.Graph.CoefficientFormula.Generic

/-!
# The initial graph differential in any isometric ambient chart

The initial untraced label contraction has zero trace. Thus the
derivative of its normalizing factor contributes nothing, and the
value of that factor is exactly minus one. The height term comes
from the actual normal evolution in the product labels.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false


namespace Curvature.Graph.Jacobi

@[reducible] scoped instance slopeGroup : NormedAddCommGroup Slope := inferInstance
@[reducible] scoped instance slopeSpace : NormedSpace ℝ Slope := inferInstance
@[reducible] scoped instance hessGroup : NormedAddCommGroup Hess := inferInstance
@[reducible] scoped instance hessSpace : NormedSpace ℝ Hess := inferInstance
@[reducible] scoped instance hessModule : Module ℝ Hess := hessSpace.toModule
@[reducible] scoped instance variableGroup : NormedAddCommGroup Variables := inferInstance
@[reducible] scoped instance variableSpace : NormedSpace ℝ Variables := inferInstance
@[reducible] scoped instance variableModule : Module ℝ Variables := variableSpace.toModule

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)


open WaveAtlas (Collar CollarParameters)
open NormalFoliation (box box_target box_atlas)
variable {c : CollarParameters} {D : MaximalData} (C : Collar c D)
    {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas S ∞ D.M)
    {O : Set Einstein.X} {V : Set Param} {G : MetricField} {Z : WaveMap} {x : X}

local notation "F₀" => Atlas.coefficients (box c.origin χ) C.d.metric
local notation "N₀" => C.d.lapseIn χ
local notation "h₀" => C.d.spatialIn χ
local notation "W₀" => Set.prod (c.interval : Set ℝ) χ.target


variable (P : Chart.MetricPullbackOn Z (Atlas.coefficients (box c.origin χ) C.d.metric) G V V O)
    (hs : V ⊆ (c.interval : Set ℝ) ×ˢ χ.target)

include hχ P hs

theorem spacelike_zero {z : Param} (hz : z ∈ V) :
    (induced G Z z 0).PosDef := by
  have hw := hs hz
  rw [initial_induced (F := F₀) (h := h₀) (G := G) (Z := Z) (n := N₀) (z := z) P (C.d.block c.origin hχ) hz hw]
  change (Chart.gram (Atlas.coefficients χ (C.d.h z.1) z.2) b₀).PosDef
  rw [Harmonic.gram_metricMatrix]
  exact (Harmonic.coordinate_metric (C.d.riemannian z.1 hw.1) hχ).pos _ hw.2

theorem initial_value (hx : (0,x) ∈ V) : evaluation G Z x 0 = 0 :=
  (slice_formula P (C.d.block c.origin hχ) hx (hs hx)
    (spacelike_zero C hχ P hs hx)).trans (initial_mean C hχ (hs hx).2)

theorem initial_differentiable (hx : (0,x) ∈ V) :
    DifferentiableAt ℝ (evaluation G Z x) 0 := by
  have ht := fun z (hz : z ∈ V) => time_negative P (C.d.block c.origin hχ) hz (hs hz)
  have he := jetMean_smooth P.target P.source.isOpen P.smooth P.mapsTo ht hx
    (spacelike_zero C hχ P hs hx) 0
  let L : Variables → Param × Slope × Hess := fun w => ((w.1,x),w.2)
  exact (he.differentiableAt (by simp)).comp (f := L) 0
    ((differentiableAt_fst.prodMk (differentiableAt_const x)).prodMk differentiableAt_snd)

theorem height_partial (hx : (0,x) ∈ V) :
    fderiv ℝ (evaluation G Z x) 0 (1,0,0) =
      Initial.normSq D.metric D.k (χ.symm x) := by
  let J := NormalFoliation.mean h₀ (k N₀ F₀)
  let L : ℝ → Variables := fun t => (t,0,0)
  let K : ℝ → Param := fun t => (t,x)
  have hd : HasDerivAt L (1,0,0) 0 := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) ((0,0):Slope × Hess))
  have hk : HasDerivAt K (time X) 0 := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
  have hm : DifferentiableAt ℝ J (0,x) :=
    ((C.d.block c.origin hχ).mean_smooth.contDiffAt
      ((C.d.block c.origin hχ).isOpen.mem_nhds (hs hx))).differentiableAt (by simp)
  have he : evaluation G Z x ∘ L =ᶠ[𝓝 0] J ∘ K := by
    filter_upwards [hk.continuousAt.preimage_mem_nhds (P.source.isOpen.mem_nhds hx)] with t ht
    exact slice_formula P (C.d.block c.origin hχ) ht (hs ht) (spacelike_zero C hχ P hs ht)
  exact (((initial_differentiable C hχ P hs hx).hasFDerivAt.comp_hasDerivAt 0 hd).unique
    ((hm.hasFDerivAt.comp_hasDerivAt 0 hk).congr_of_eventuallyEq he)).trans
      (initial_height C hχ (hs hx).2)

theorem spatial_partial (hx : (0,x) ∈ V) (p : Slope) (Q : Hess) :
    fderiv ℝ (evaluation G Z x) 0 (0,p,Q) = -spatialTerm h₀ (0,x) p Q := by
  let z : Param := (0,x)
  let m (t : ℝ) := multiplier G Z z (t • p)
  let r (t : ℝ) := contraction F₀ z (t • p) (t • Q)
  let L : ℝ → Variables := fun t => (0,t • p,t • Q)
  have hL : HasDerivAt L (0,p,Q) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const p).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const Q))
  have hg := C.d.block c.origin hχ
  have hp := spacelike_zero C hχ P hs hx
  have ht := fun w (hw : w ∈ V) => time_negative P hg hw (hs hw)
  have hn := normal_smooth P.target P.source.isOpen P.smooth P.mapsTo ht hx hp
  have hd : DifferentiableAt ℝ m 0 := by
    have HN : DifferentiableAt ℝ (fun t : ℝ => normal G Z z (t • p)) 0 := by
      have hh : DifferentiableAt ℝ (fun t : ℝ => (z,t • p)) 0 := by fun_prop
      exact DifferentiableAt.comp (f := fun t : ℝ => (z,t • p)) 0 (show DifferentiableAt ℝ
        (fun w : Param × Slope => normal G Z w.1 w.2) (z,(0:ℝ) • p)
          by simpa [z] using hn.differentiableAt (by simp)) hh
    exact (G (Z z)).differentiableAt.comp _ HN |>.clm_apply (differentiableAt_const (timeVector Z z))
  have he : evaluation G Z x ∘ L =ᶠ[𝓝 0] fun t => m t * r t := by
    have hu : ContinuousAt (fun t : ℝ => t • p) 0 := by fun_prop
    have ht' : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by simpa using hu.tendsto
    filter_upwards [ht'.eventually (near_positive P hx hp)] with t ht
    exact contraction_formula P hx ht _
  have hm : m 0 = -1 := by
    rw [show m 0 = multiplier G Z z ((0:ℝ) • p) from rfl,zero_smul,time_coefficient P hg hx (hs hx)]
    exact congrArg Neg.neg (C.initial_lapse _)
  have hr : r 0 = 0 := by
    have hh := he.eq_of_nhds
    rw [Function.comp_apply,show L 0 = 0 by simp [L],initial_value C hχ P hs hx,hm,neg_one_mul] at hh
    exact neg_eq_zero.mp hh.symm
  have h₁ : HasDerivAt r (spatialTerm h₀ z p Q) 0 :=
    contraction_derivative P hg hx (hs hx) hp (initial_lapse_space C hχ (hs hx).2) p Q
  have hh := hd.hasDerivAt.mul h₁
  rw [hm,hr,mul_zero,zero_add,neg_one_mul] at hh
  have hdiff : DifferentiableAt ℝ (evaluation G Z x) (L 0) := by
    simpa only [L,zero_smul,show ((0,0,0) : Variables) = 0 by rfl] using
      initial_differentiable C hχ P hs hx
  have hj := (hdiff.hasFDerivAt.comp_hasDerivAt 0 hL).unique (hh.congr_of_eventuallyEq he)
  rwa [show L 0 = 0 by simp [L]] at hj

theorem initial_derivative (hx : (0,x) ∈ V) (d : ℝ) (p : Slope) (Q : Hess) :
    fderiv ℝ (evaluation G Z x) 0 (d,p,Q) =
      linear (Harmonic.metricMatrix χ D.g) x (Initial.normSq D.metric D.k (χ.symm x)) d p Q := by
  have hd : (d,p,Q) = d • ((1,0,0) : Variables) + (0,p,Q) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [hd,map_add,map_smul,height_partial C hχ P hs hx,spatial_partial C hχ P hs hx,
    spatial_coefficients C hχ (hs hx).2,smul_eq_mul,linear,mul_comm d,sub_eq_add_neg]

end Curvature.Graph.Jacobi
