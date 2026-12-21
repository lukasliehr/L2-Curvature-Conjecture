import Curvature.Graph.Intrinsic.Embedding.Frame

/-!
# The geometric second form in the wave array

Differentiate the clock normal along the inclusion in product
coordinates. Metric compatibility and orthogonality convert that
calculation into the acceleration formula in wave coordinates.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open NormalFoliation (Data)
open NormalFoliation.Data (timeField)

local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    {J I : Opens ℝ} {f : J × Y → I} (h : Clock.Ordered X f)
    (d : Data (E := X) I Y) (hs : Clock.Spacelike d f) (s : J)
    {c : OpenPartialHomeomorph Y X} {y : Y} (hc : c ∈ maximalAtlas S ∞ Y)
    (hy : y ∈ c.source)

open Atlas
open NormalFoliation (box box_source box_atlas)
open Sobolev (axis)
open Jacobi (lift row)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000


include hs hc hy

theorem acceleration_formula (a : I) (v w : TangentSpace S y) :
    let b := box a c
    let F := coefficients b d.metric
    let z := ((f (s,y)).val,c y)
    let e := differential hc hy
    let p := fderiv ℝ (read f s c) (c y)
    let Q := fderiv ℝ (fderiv ℝ (read f s c)) (c y)
    let n := differential (box_atlas a hc) (source (f := f) s hy a) (N h d s y)
    (spacelike h d hs s).k y v w = F z n (Q (e v) (e w) • NormalFoliation.time X +
      Chart.christoffel F z (lift p (e v)) (lift p (e w))) := by
  intro b F z e p Q n
  let L := vectorCoords b (normalVector h d)
  let r := read f s c
  have hb := box_atlas a hc
  have h₀ := source (f := f) s hy a
  have he : b (graph f s y) = z := rfl
  have hz : z ∈ b.target ∩ b.symm ⁻¹' range (Clock.graphMap f) := by
    refine ⟨b.map_source h₀,?_⟩
    change b.symm (b (graph f s y)) ∈ range (Clock.graphMap f)
    rw [b.left_inv h₀]
    exact in_image s y
  have hL : ContDiffAt ℝ ∞ L z :=
    (normal_coordinates h d hs hb).contDiffAt
      ((b.isOpen_inter_preimage_symm h.local_diffeo.isOpen_range).mem_nhds hz)
  have hN := ((vectorCoords_regularAt_iff hb h₀ (X := normalVector h d)
    (by simp : (∞:ℕ∞ω) + 1 ≤ (∞:ℕ∞ω))).mp hL).mdifferentiableAt (by simp)
  have hl : L z = n := vectorCoords_apply hb h₀ _
  have hr : ContDiffAt ℝ ∞ r (c y) :=
    (read_smooth h s hc).contDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have hz' : (r (c y),c y) = z := Prod.ext (read_apply s hy) rfl
  have hav : ∀ᶠ u in 𝓝 (c y), F (r u,u) (L (r u,u)) (lift (fderiv ℝ r u) (e w)) = 0 := by
    filter_upwards [c.open_target.eventually_mem (c.map_source hy)] with u hu
    obtain ⟨y',hy',rfl⟩ := c.surjOn hu
    rw [show r (c y') = _ from read_apply (f := f) s hy']
    exact normal_orthogonal h d s hc hy' a (e w)
  have ha := acceleration (d.smooth.chart_metric hb)
    (show (r (c y),c y) ∈ b.target from hz'.symm ▸ hz.1) hr
    (by rw [hz']; exact hL.differentiableAt (by simp) : DifferentiableAt ℝ L (r (c y),c y))
    (e v) (e w) hav
  dsimp only at ha
  rw [hz',hl] at ha
  rw [Hypersurface.Spacelike.k_apply,
    Hypersurface.derivativeAlong_extension (Y := N h d s) (Z := normalVector h d) d.smooth
      ((smooth_graph h s).mdifferentiable (by simp) y) hN (Eventually.of_forall fun _ => rfl),
    product_metric d s hc hy a,d.smooth.vectorDerivative_inChart hb h₀ hN,
    tangent_push h s hc hy,tangent_push h s hc hy]
  exact ha

variable {G : MetricField} {Z : WaveMap} {V : Set Param} {O : Set Einstein.X}

theorem second_in_wave
    (a : I) (P : Chart.MetricPullbackOn Z (coefficients (box a c) d.metric) G V V O)
    (hz : ((f (s,y)).val,c y) ∈ V)
    (ht : G (Z ((f (s,y)).val,c y)) (timeVector Z ((f (s,y)).val,c y))
      (timeVector Z ((f (s,y)).val,c y)) < 0)
    (hp : (induced G Z ((f (s,y)).val,c y) (fderiv ℝ (read f s c) (c y))).PosDef)
    (i j : Fin 3) :
    let e := (differential hc hy).symm
    let r := read f s c
    (spacelike h d hs s).k y (e (axis i)) (e (axis j)) =
      secondForm G Z ((f (s,y)).val,c y) (fderiv ℝ r (c y))
        (fderiv ℝ (fderiv ℝ r) (c y)) (i,j) := by
  intro e r
  have ha := acceleration_formula h d hs s hc hy a (e (axis i)) (e (axis j))
  simp only [e,ContinuousLinearEquiv.apply_symm_apply] at ha
  rw [ha,P.metric _ hz,Jacobi.push_second P hz,wave_normal h d hs s hc hy a P hz ht hp]
  rfl

end Curvature.Graph.Intrinsic
