import Curvature.Optical.CutRows.Model

/-!
# Verifying tensor representatives by pointwise chart evaluation

For the fixed spatial chart the same tangent coordinate map works
everywhere near the cut point. The total inverses chosen for different
base points need only agree where the cut chart is defined.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Atlas Chart CutLevel CutAmbient
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "S" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,Plane)
attribute [local instance] CutLevel.finite

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s}

def axis (A : C.ChartAt) (p : C.level v) (x : C.tangent p) : ℝ × E :=
  (0,mfderiv S S A.chart p.val (C.inclusion p x))

theorem axis_eq (R : C.Realization t A Q L) (x : C.tangent p) : axis A p x = R.push x :=
  (R.lift x).symm

theorem axis_coords {q : C.level v} (hx : q.val ∈ A.chart.source) (x : C.tangent q) :
    letI := (C.embedded v).charted
    axis A q x = C.vertical (mfderiv P P (C.cutChart v A p) q x) := by
  letI := (C.embedded v).charted
  exact C.slice_inclusion v A q hx x

variable (R : C.Realization t A Q L)
include R

theorem tensor_extends_of {r : ℕ} {G : (ℝ × E) → (ℝ × E) [×r]→L[ℝ] ℝ}
    {H : C.CovField v r}
    (h : ∀ q : C.level v, q.val ∈ A.chart.source → A.chart q.val ∈ Q.Y →
      ∀ w : Fin r → C.tangent q, value (H q) w =
        G (atCut t A q) (fun i => axis A q (w i))) :
    C.TensorExtends t A p H G := by
  letI := (C.embedded v).charted
  have hc : ContinuousAt (fun q : C.level v => A.chart q.val) p :=
    (A.chart.continuousAt R.source).comp continuous_subtype_val.continuousAt
  unfold TensorExtends
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (A.chart.open_source.mem_nhds R.source),hc.preimage_mem_nhds (Q.open_space.mem_nhds R.mem)]
    with q hx hy
  intro w
  have he : C.insert t v (C.cutChart v A p q) = atCut t A q := C.insert_chart t v A q hx
  rw [h q hx hy w,he]
  exact congrArg (G _) (funext fun i => axis_coords hx (w i))

theorem one_extends_of {G : (ℝ × E) → Lin (ℝ × E) ℝ} {f : C.CovField v 1}
    (h : ∀ q : C.level v, q.val ∈ A.chart.source → A.chart q.val ∈ Q.Y →
      ∀ x : C.tangent q, oneFormEquiv _ (f q) x = G (atCut t A q) (axis A q x)) :
    C.TensorExtends t A p f (one G) := by
  refine tensor_extends_of R fun q hx hy w => ?_
  rw [value_one]
  exact h q hx hy (w 0)

theorem two_extends_of {G : (ℝ × E) → Form (ℝ × E)} {f : C.CovField v 2}
    (h : ∀ q : C.level v, q.val ∈ A.chart.source → A.chart q.val ∈ Q.Y →
      ∀ x y : C.tangent q, bilinear (f q) x y =
        G (atCut t A q) (axis A q x) (axis A q y)) :
    C.TensorExtends t A p f (two G) := by
  refine tensor_extends_of R fun q hx hy w => ?_
  rw [value_two]
  exact h q hx hy (w 0) (w 1)

end Curvature.Optical.CutRows
