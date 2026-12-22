import Curvature.Optical.Hodge.Analysis.Connection
import Curvature.Heat.Parameter.Slab
import Curvature.Heat.Resolutions

/-!
# Comparable leaves for the heat calculus

Definition 76.1 (`st:hodge:setting`), part (8). Metric comparison
is needed here only. The comparison constant may vary with time
and the orthonormal frame need not satisfy a global derivative bound.
The connection on component lists agrees with the derivative used in
the area Sobolev graph.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Bundle
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge
open Sharp (X)
open Heat.Parameter (Time Lists)
open Sharp.Frame (Leaf Slab)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} {H : Setting s E M}

structure Comparison (H : Setting s E M) where
  K : Time s → ℝ
  one : ∀ t, 1 ≤ K t
  bounds : ∀ t x v, (K t)⁻¹ * ‖v‖^2 ≤ H.γ (t,x) v v ∧ H.γ (t,x) v v ≤ K t * ‖v‖^2

namespace Comparison

variable (C : Comparison H) (t : Time s) {r : ℕ}

local notation "I" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def plane : Heat.Plane.Comparable (C.K t) where
  one_le := C.one t
  g y := H.γ (t,y)
  smooth := contDiffOn_univ.mp (H.γ_smooth.comp (f := fun y => (t.val,y))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨t.property,hx⟩)
  symm := (H.γ_metric t.property).symm
  bounds := C.bounds t

def leaf : Leaf (C.K t) ⊤ :=
  Heat.Parameter.unrestricted (C.plane t) (H.e t) (H.axis_regular t.property)
    (H.parallel.ortho _ t.property)

theorem measure : (C.leaf t).P.μ = H.area t :=
  ((C.plane t).volume_eq).symm.trans (H.area_metric t.property)

theorem joint : Heat.Parameter.Joint (K := C.K) (M := fun _ => ⊤) C.leaf := by
  let j := fun z : Time s × X => (z.1.val,z.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm (z : Time s × X) : j z ∈ Icc 0 s ×ˢ (univ : Set X) := ⟨z.1.property,trivial⟩
  exact ⟨H.γ_smooth.continuousOn.comp_continuous hj hm,
    (Slab.spatial (f := fun t x => H.γ (t,x)) H.time.1 H.γ_smooth).continuousOn.comp_continuous hj hm,
    fun i => (H.parallel.smooth i).continuousOn.comp_continuous hj hm,
    fun i => (Slab.spatial (f := fun t x => H.e t x i) H.time.1
      (H.parallel.smooth i)).continuousOn.comp_continuous hj hm⟩

private theorem coords (u : TangentField X X) (x : X) :
    Atlas.vectorCoords (chartAt X x) u = (fun y => (u y : X)) := by
  funext y
  have he := Atlas.vectorCoords_apply (chart_mem_maximalAtlas («I» := I) (n := ∞) x)
    (show y ∈ (chartAt X x).source from mem_univ _) u
  rw [Atlas.differential_apply] at he
  change _ = mfderiv I I (id : X → X) y (u y) at he
  rw [mfderiv_id] at he
  exact he

theorem omega (x : X) (i j k : Fin 2) :
    (C.leaf t).omega x (H.e t x i) j k = H.omega t.property i j k x := by
  let Z := H.axis t i
  have he := (H.γ_metric t.property).cov_inChart
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) (mem_chart_source X x)
    ((H.axis_smooth t.property k).mdifferentiable (by simp) x) Z
  have hm : Atlas.coefficients (chartAt X x) (fun y => H.γ (t,y)) = (C.plane t).g :=
    Temporal.Interior.coefficients_refl _
  erw [coords,Chart.vectorDeriv,coords,coords,hm] at he
  exact congrArg (fun v => H.γ (t,x) v (H.e t x j)) he.symm

theorem derivative (u : X → Components ℝ r) (x : X) (i : Fin 2) :
    (C.leaf t).derivative u x (H.e t x i) = H.grad t.property u x i := by
  rw [Sharp.Frame.Leaf.derivative_apply]
  change _ - Sharp.Frame.Slot.action ((C.leaf t).omega x (H.e t x i)) (u x) =
    H.conn t.property u x i
  rw [Setting.conn,Components.action_real,show (C.leaf t).omega x (H.e t x i) =
    (fun j k => H.omega t.property i j k x) from funext fun j => funext (C.omega t x i j)]

end Comparison
end Curvature.Optical.Hodge
