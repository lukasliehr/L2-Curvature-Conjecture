import Curvature.Parabolic.Continuation.Windows.Clock

/-!
# Translating the equation on a restart window

For `st:fd023-1:restart-windows` the local equation is written
with the offset already added. Its right hand side uses only the
height and derivatives of one spatial slice. This allows exactly
the same equation after the time change.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Graph (Plane Field Label spatial slope hessian rhs)
open Sobolev (Domain Hs axis)

theorem slice_rhs (g k : Field) {f h : Label → ℝ} {s t : ℝ}
    (he : ∀ x, f (s,x) = h (t,x)) (x : Plane) :
    rhs g k f (s,x) = rhs g k h (t,x) := by
  have hs (i : Fin 2) (y : Plane) : spatial i f (s,y) = spatial i h (t,y) :=
    congrArg (fun F => lineDeriv ℝ F y (axis i)) (funext he)
  have hp : slope f (s,x) = slope h (t,x) := PiLp.ext fun i => hs i x
  have hd : hessian f (s,x) = hessian h (t,x) :=
    Matrix.ext fun i j => congrArg (fun F => lineDeriv ℝ F x (axis i)) (funext (hs j))
  rw [rhs,rhs,hd,Graph.metric,Graph.metric,Graph.source,Graph.source,
    Graph.Φ,Graph.Φ,hp,he]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {ht : 0 < T} {U : Set E}

def shiftedHeight (c : ℝ) (F : Pointwise.Family ht U) (l : E) (w : Label) :=
  c + w.1 + F.value (l,w)

theorem shifted_value (c : ℝ) (F : Pointwise.Family ht U) {l : E} (hl : l ∈ U)
    {s : ℝ} (hs : s ∈ Icc c (c+T)) (x : Plane) :
    (path (slide c F) hl).height (s,x) = shiftedHeight c F l (s-c,x) := by
  change s + (slide c F).value (l,s,x) = c + (s-c) + F.value (l,s-c,x)
  rw [slide_value F l hs,show c + (s-c) = s by ring]

theorem shifted_equation (g k : Field) (c : ℝ) (F : Pointwise.Family ht U) {l : E}
    (hl : l ∈ U) (h : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt
      (fun r => shiftedHeight c F l (r,x)) (rhs g k (shiftedHeight c F l) (t,x)) (Icc 0 T) t)
    {s : ℝ} (hs : s ∈ Icc c (c+T)) (x : Plane) :
    HasDerivWithinAt (fun r => (path (slide c F) hl).height (r,x))
      (rhs g k (path (slide c F) hl).height (s,x)) (Icc c (c+T)) s := by
  rw [slice_rhs g k (shifted_value c F hl hs)]
  exact (derivative (c := c) (h _ (maps c T hs) x)).congr_of_mem
    (fun _ hr => shifted_value c F hl hr x) hs

end Curvature.Parabolic.Continuation.Windows
