import Curvature.Initial.HorizontalDerivatives.Horizontal

/-!
# Lifts of horizontal components and the tangent subspace

Compact planar tests lift to compact tangent fields on the graph.
The horizontal projection is a left inverse, and on smooth tangent
data it is also a right inverse. Both facts extend by continuity.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open HorizontalCalculus (Mult Scalar row_eq total total_nonneg)
open ForcedStrip.Leaf (Charts Acts)
open Horizontal.FourierDerivative (derivative part)
open IncomingMultipliers (embed)

open ForcedStrip.Leaf (tangentSpace tests mem_tangentSpace vectorPart Core dense_core)
variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)
local notation "φX" => (fun y => F.X w (s,y))
local notation "γ" => F.gamma g w s
local notation "P" => F.push w s
local notation "Γ" => Chart.christoffel (field g)
local notation "Γ₀" => Chart.christoffel (field γ)

variable {b : ℝ} (hb : |b| ≤ 3/2)

def extend (F : Phase) (w : Sphere) (v : Fin 3 → Scalar) : CVec :=
  fun i x => v i (F.foot w x)

theorem pull_extend (v : Fin 3 → Scalar) (i : Fin 3) :
    pull F w s (extend F w v i) = v i := by
  funext y
  rw [pull,extend,F.foot_X]

theorem extend_smooth {v : Fin 3 → Scalar} (hv : ∀ i, ContDiff ℝ (∞:ℕ∞ω) (v i)) :
    SmoothRow F w s (extend F w v) :=
  fun i => smooth_of_global ((hv i).comp (EntireGraph.foot_smooth _))

theorem lift_part (L : ℂ →L[ℝ] ℝ) (v : Fin 2 → Scalar) (y : Plane) :
    vectorPart L (extend F w (product (liftMatrix F w s) v)) (φX y) =
      P y (∑ i, L (v i y) • axis i) := by
  apply PiLp.ext
  intro j
  change L (pull F w s (extend F w (product (liftMatrix F w s) v) j) y) = _
  rw [pull_extend,product,map_sum,map_sum]
  change _ = (EuclideanSpace.proj j : Ambient →L[ℝ] ℝ)
    (∑ i, P y (L (v i y) • axis i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [liftMatrix,embed,← Complex.real_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem lift_horizontal (hs : s ∈ times 2) (v : Fin 2 → Scalar) :
    horizontal F w s (extend F w (product (liftMatrix F w s) v)) = v := by
  funext i y
  have he (L : ℂ →L[ℝ] ℝ) :
      L (horizontal F w s (extend F w (product (liftMatrix F w s) v)) i y) = L (v i y) := by
    rw [← horizontal_part,lift_part,F.foot_push w hs]
    let c : Plane := WithLp.toLp 2 fun j => L (v j y)
    exact congrArg (fun z : Plane => z i) (sum_coord_axis c)
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

include h

theorem lift_tangent (v : Fin 2 → Scalar) :
    Tangent F w s (extend F w (product (liftMatrix F w s) v)) := by
  intro x hx
  have he : F.X w (s,F.foot w x) = x := by rw [← hx.2]; exact F.X_labels w hx.1
  have ht (y : Plane) (L : ℂ →L[ℝ] ℝ) :
      F.du w (φX y) (vectorPart L (extend F w (product (liftMatrix F w s) v)) (φX y)) = 0 := by
    rw [lift_part,push_du h]
  exact ⟨by simpa only [he] using! ht (F.foot w x) Complex.reCLM,
    by simpa only [he] using! ht (F.foot w x) Complex.imCLM⟩

theorem horizontal_lift {V : CVec} (ht : Tangent F w s V) (i : Fin 3) :
    product (liftMatrix F w s) (horizontal F w s V) i = pull F w s (V i) := by
  funext y
  let v := horizontal F w s V
  have he (L : ℂ →L[ℝ] ℝ) (hv : F.du w (φX y) (vectorPart L V (φX y)) = 0) :
      L (product (liftMatrix F w s) v i y) = L (pull F w s (V i) y) := by
    have hh := lift_part (F := F) (w := w) (s := s) L v y
    have hc : ∑ j, L (v j y) • axis j = F.foot w (vectorPart L V (φX y)) := by
      conv_rhs => rw [← sum_coord_axis (F.foot w _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [horizontal_part]
    rw [hc,push_foot h y _ hv] at hh
    have hi := congrArg (fun z : Ambient => z i) hh
    change L (pull F w s (extend F w (product (liftMatrix F w s) v) i) y) = _ at hi
    rw [pull_extend] at hi
    exact hi
  exact Complex.ext (he Complex.reCLM (ht _ (mem F w h.time y)).1)
    (he Complex.imCLM (ht _ (mem F w h.time y)).2)

include hb

theorem lift_test {z : Row (Fin 2) b} (hz : z ∈ Core (Fin 2) b) :
    liftRow h hb z ∈ tests F w s b := by
  obtain ⟨v,hv,hc⟩ := hz
  let G := product (liftMatrix F w s) v
  have hg := lift_charts h hb hv
  refine ⟨extend F w G,fun i => ⟨extend_smooth hg.1 i,?_⟩,lift_tangent h v,fun i => ?_⟩
  · change HasCompactSupport (pull F w s (extend F w G i))
    rw [pull_extend]
    have he : G i = (liftMatrix F w s i 0 * v 0) + (liftMatrix F w s i 1 * v 1) :=
      funext fun _ => Fin.sum_univ_two _
    rw [he]
    exact (hc 0).mul_left.add (hc 1).mul_left
  rw [pull_extend]
  exact hg.2 i

theorem lift_mem (z : Row (Fin 2) b) : liftRow h hb z ∈ tangentSpace F w s b :=
  closure_minimal (s := Core (Fin 2) b)
    (t := (liftRow h hb) ⁻¹' (tangentSpace F w s b : Set (Row (Fin 3) b)))
    (fun _ hz => mem_tangentSpace _ _ _ (lift_test h hb hz))
    ((Submodule.isClosed_topologicalClosure _).preimage (liftRow h hb).continuous)
    (dense_core _ _ z)

theorem project_lift (z : Row (Fin 2) b) : projectRow F w b (liftRow h hb z) = z := by
  refine closure_minimal (s := Core (Fin 2) b)
    (t := {x | projectRow F w b (liftRow h hb x) = x}) ?_
    (isClosed_eq ((projectRow F w b).continuous.comp (liftRow h hb).continuous)
      continuous_id) (dense_core _ _ z)
  rintro u ⟨v,hv,_⟩
  let G := product (liftMatrix F w s) v
  have hg := lift_charts h hb hv
  have hh : RepresentsC F w s (extend F w G) (liftRow h hb u) := by
    intro i
    rw [pull_extend]
    exact hg.2 i
  have he := project_charts h (extend_smooth hg.1) hh
  rw [lift_horizontal h.time] at he
  exact he.unique hv

theorem lift_project_smooth {V : CVec} (hv : SmoothRow F w s V) (ht : Tangent F w s V)
    {z : Row (Fin 3) b} (hz : RepresentsC F w s V z) :
    liftRow h hb (projectRow F w b z) = z := by
  have hi := lift_charts h hb (project_charts h hv hz)
  funext i
  have he := hi.2 i
  rw [horizontal_lift h ht i] at he
  exact he.unique (hz i)

theorem lift_project {z : Row (Fin 3) b} (hz : z ∈ tangentSpace F w s b) :
    liftRow h hb (projectRow F w b z) = z := by
  let L := (liftRow h hb).comp (projectRow F w b)
  let M := (L - ContinuousLinearMap.id ℂ _).ker
  have he : Submodule.span ℂ (tests F w s b) ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro u ⟨v,hv,ht,hu⟩
    exact sub_eq_zero.mpr (lift_project_smooth h hb (fun i => (hv i).1) ht hu)
  have hc : IsClosed (M : Set (Row (Fin 3) b)) := ContinuousLinearMap.isClosed_ker _
  exact sub_eq_zero.mp ((Submodule.topologicalClosure_minimal _ he hc) hz)

end Curvature.Initial.HorizontalDerivatives
