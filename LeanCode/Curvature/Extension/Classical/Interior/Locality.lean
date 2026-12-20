import Curvature.Extension.Classical.Interior.Basic
import Curvature.Extension.Classical.Agreement.Congruence

/-!
# Locality and translation of the smooth residual

Agreement on a neighbourhood after an optional translation suffices.
All identities use Cartesian derivatives at the point, including the
derivatives of the connection and the projected second form.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Extension.Classical.Interior

open Radial (partial₁ partial₂)

variable {a x : X}

private theorem first_partial {f g : X → ℝ} (he : f =ᶠ[𝓝 x] translate a g) (i : Spatial) :
    partial₁ i f =ᶠ[𝓝 x] translate a (partial₁ i g) := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  rw [partial₁, hy]
  unfold translate
  rw [fderiv_comp_add_right]
  rfl

private theorem matrix_partial {f g : X → Matrix3} (he : f =ᶠ[𝓝 x] translate a g)
    (i j k : Spatial) :
    partial₁ i (fun y => f y j k) =ᶠ[𝓝 x] translate a (partial₁ i (fun y => g y j k)) :=
  first_partial (he.fun_comp fun M : Matrix3 => M j k) i

private theorem connection {g g' : X → Matrix3} (he : g =ᶠ[𝓝 x] translate a g')
    (i j k : Spatial) :
    christoffel partial₁ g i j k =ᶠ[𝓝 x] translate a (christoffel partial₁ g' i j k) := by
  filter_upwards [he, eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr (matrix_partial he i j)] with y hy hd
  exact christoffel_congr_at (d := partial₁) (d' := partial₁) (g' := g') (x' := y + a)
    hy hd i j k

theorem Nloc_local {V U V' U' : X → Matrix3}
    (hV : V =ᶠ[𝓝 x] translate a V') (hU : U =ᶠ[𝓝 x] translate a U') :
    Nloc V U x = Nloc V' U' (x + a) := by
  let g := fun y => Radial.euclideanMetric + V y
  let g' := fun y => Radial.euclideanMetric + V' y
  let k := fun y => project (g y) (U y)
  let k' := fun y => project (g' y) (U' y)
  have hg : g =ᶠ[𝓝 x] translate a g' := hV.fun_comp (Radial.euclideanMetric + ·)
  have hk : k =ᶠ[𝓝 x] translate a k' := by
    filter_upwards [hg, hU] with y hy hu
    exact congrArg₂ project hy hu
  have eg : g x = g' (x + a) := hg.eq_of_nhds
  have ek : k x = k' (x + a) := hk.eq_of_nhds
  have h₁ (i j l : Spatial) : partial₁ i (fun y => U y j l) x =
      partial₁ i (fun y => U' y j l) (x+a) := (matrix_partial hU i j l).eq_of_nhds
  have h₂ (i j l m : Spatial) : partial₂ i j (fun y => V y l m) x =
      partial₂ i j (fun y => V' y l m) (x+a) :=
    (first_partial (matrix_partial hV j l m) i).eq_of_nhds
  have hh (i j l : Spatial) : partial₁ i (fun y => k y j l) x =
      partial₁ i (fun y => k' y j l) (x+a) := (matrix_partial hk i j l).eq_of_nhds
  have hΓ (i j l : Spatial) : christoffel partial₁ g i j l x =
      christoffel partial₁ g' i j l (x+a) := (connection hg i j l).eq_of_nhds
  have hΓ' (i j l m : Spatial) : partial₁ i (christoffel partial₁ g j l m) x =
      partial₁ i (christoffel partial₁ g' j l m) (x+a) :=
    (first_partial (connection hg j l m) i).eq_of_nhds
  change localLinear V U x - WithLp.toLp 2
      (scalarCurvature partial₁ g x - normKsq g k x, divergence partial₁ g k x) = _
  simp only [Nloc, localLinear, scalarCurvature, normKsq, divergence, h₁, h₂, eg, ek, hh, hΓ, hΓ']
  rfl

theorem nonlinear_congr {f g : X → CorrectionValue} {x : X} (h : f =ᶠ[𝓝 x] g) :
    nonlinear f x = nonlinear g x := by
  have he : f =ᶠ[𝓝 x] translate 0 g := by unfold translate; simpa using h
  have hV : matrixField (first f) =ᶠ[𝓝 x] translate 0 (matrixField (first g)) :=
    he.fun_comp fun v => entries v.fst.val
  have hU : matrixField (second f) =ᶠ[𝓝 x] translate 0 (matrixField (second g)) :=
    he.fun_comp fun v => entries (includeSym0 v.snd).val
  simpa only [add_zero, nonlinear] using Nloc_local hV hU

theorem nonlinear_translate (h : X) (f : X → CorrectionValue) :
    nonlinear (translate h f) = translate h (nonlinear f) := by
  funext x
  exact Nloc_local (a := h) (V' := matrixField (first f)) (U' := matrixField (second f))
    EventuallyEq.rfl EventuallyEq.rfl

end Curvature.Extension.Classical.Interior
