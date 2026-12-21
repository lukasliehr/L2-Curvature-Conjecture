import Curvature.Geometry.FoliatedMetric.Orientation
import Curvature.Hypersurface.Along

/-!
# The intrinsic second form in every product chart

For `st:geometry:normal-foliation`, restrict the global normal to the
inclusion, keeping the minus sign of the timelike second fundamental
form. The resulting bilinear field agrees with the coordinate expression
used for the metric and volume evolution equations.
-/

open Filter Set Module Manifold IsManifold Bundle TopologicalSpace
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.NormalFoliation.Data

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] {I : Opens ℝ}
    [IsManifold 𝓘(ℝ,E) ∞ M] (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

theorem lapse_smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ d.lapseValue := by
  intro q
  let χ := chartAt E q.2
  have hχ := chart_mem_maximalAtlas («I» := S) (n := ∞) q.2
  have hq : q ∈ (box q.1 χ).source := mem_chart_source (ℝ × E) q
  have he : d.lapseValue =ᶠ[𝓝 q] d.lapseIn χ ∘ (box q.1 χ) := by
    filter_upwards [(box q.1 χ).open_source.eventually_mem hq] with p hp
    simp only [Function.comp_apply,lapseIn,lapseValue,box_apply,χ.left_inv hp.2]
  have hs : ContDiffOn ℝ ∞ (d.lapseIn χ) (box q.1 χ).target := by
    rw [box_target]
    exact d.lapse χ hχ
  have ht := hs.contDiffAt ((box q.1 χ).open_target.mem_nhds ((box q.1 χ).map_source hq))
  exact (ht.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas
    (box_atlas q.1 hχ) hq)).congr_of_eventuallyEq he

open Classical in
/-- The extension off I only serves to state joint smoothness on I. -/
def second (s : ℝ) : BilinearField S M :=
  if hs : s ∈ I then
    Hypersurface.secondForm S A d.smooth (fun x => (⟨s,hs⟩,x)) (fun x => d.T (⟨s,hs⟩,x))
  else 0

theorem second_apply (s : I) (x : M) (u v : TangentSpace S x) :
    d.second s x u v =
      -d.metric (s,x) (d.smooth.vectorDerivative d.T (s,x) (0,u)) (0,v) := by
  rw [second,dif_pos s.property,Hypersurface.secondForm_apply]
  have he := Hypersurface.derivativeAlong_extension (Y := fun y => d.T (s,y))
    (Z := d.T) d.smooth ((leaf_smooth s).mdifferentiable (by simp) x)
    (d.T_smooth.mdifferentiable (by simp) (s,x)) (.of_forall fun _ => rfl) u
  rw [he,leaf_deriv,leaf_deriv]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem box_vertical (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    (s : I) {x : M} (hx : x ∈ χ.source) (u : E) :
    let hp : (s,x) ∈ (box t χ).source := ⟨by rw [time_source]; trivial,hx⟩
    differential (box_atlas t hχ) hp (0,(differential hχ hx).symm u) = space u := by
  intro hp
  rw [box_deriv t hχ hp]
  exact Prod.ext rfl (ContinuousLinearEquiv.apply_symm_apply _ _)

theorem second_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) {s : ℝ} (hs : s ∈ I)
    {y : E} (hy : y ∈ χ.target) :
    coefficients χ (d.second s) y =
      k (d.lapseIn χ) (coefficients (box t χ) d.metric) (s,y) := by
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  let a : I := ⟨s,hs⟩
  let q := (a,x)
  have hp : q ∈ (box t χ).source := ⟨by rw [time_source]; trivial,hx⟩
  have hb := box_atlas t hχ
  let D := differential hb hp
  let P := fun u => (differential hχ hx).symm u
  have he (u) : D (d.smooth.vectorDerivative d.T q (0,P u)) =
      normalD (d.lapseIn χ) (coefficients (box t χ) d.metric) (box t χ q) u := by
    have H := d.smooth.vectorDerivative_inChart hb hp
      (d.T_smooth.mdifferentiable (by simp) q) (0,P u)
    have hV := d.T_inChart t hχ |>.eventuallyEq_of_mem
      ((box t χ).open_target.mem_nhds ((box t χ).map_source hp))
    rw [hV.fderiv_eq,d.T_coordinates t hχ hp,box_vertical t hχ a hx u] at H
    exact H
  ext u v
  rw [coefficients_apply hχ hx,show s = (a : ℝ) from rfl, d.second_apply]
  change -d.metric q (d.smooth.vectorDerivative d.T q (0,P u)) (0,P v) =
    k (d.lapseIn χ) (coefficients (box t χ) d.metric) (box t χ q) u v
  rw [k_apply,← he u,← box_vertical t hχ a hx v,coefficients_apply hb hp]
  exact congrArg Neg.neg (congrArg₂ (fun a b => d.metric q a b)
    (D.symm_apply_apply _).symm (D.symm_apply_apply _).symm)

theorem second_smooth (hχ : χ ∈ maximalAtlas S ∞ M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => coefficients χ (d.second z.1) z.2)
      ((I : Set ℝ) ×ˢ χ.target) := by
  intro z hz
  let t : I := ⟨z.1,hz.1⟩
  exact ((d.block t hχ).k_smooth.congr
    (fun w hw => d.second_inChart t hχ hw.1 hw.2)) z hz

end Curvature.NormalFoliation.Data
