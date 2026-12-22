import Curvature.Optical.Acceleration.Interior
import Curvature.Bel.BoundaryAlgebra.Gram

/-!
# Mixed acceleration before the curvature decomposition

The uncontracted row can be evaluated without choosing a frame. In
particular its coefficients vary continuously through a time cap.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}
    {W : Set (I × M)} {ho : IsOpen W} {hw : W ⊆ O}
    {X Y : TangentField (ℝ × E) (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem mixed_product (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.kP p) (a.smooth.vectorDerivative f.L p x.val) y.val =
      bilinear (f.kP p) ((f.screen.fibre p).sharpLeft (f.chi p) x.val) y.val := by
  letI := tangent_finite A p
  have hs := f.screen.validAt hp
  have hL : (f.screen.fibre p).proj (f.L p) = 0 := by
    change (f.screen.fibre p).proj ((f.screen.fibre p).T + (f.screen.fibre p).N) = _
    rw [map_add,hs.proj_T,hs.proj_N,zero_add]
  rw [← f.screen.two_project (f.isForm_kP (finBasis ℝ _)) hp,
    Screen.proj_eq _ y.property,f.screen_derivative_L hp x,map_sub,map_smul,hL,smul_zero,
    sub_zero,Screen.proj_eq _ (hs.sharpLeft_mem _ _)]

theorem acceleration_raw (b : Basis ι ℝ (ℝ × E)) (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.screenDerivative b f.kappaBar p) x.val y.val =
      bilinear (f.screen.derivative b f.L f.kP p) x.val y.val +
      oneFormEquiv _ (f.kappaBar p) x.val * oneFormEquiv _ (f.kappaBar p) y.val +
      bilinear (f.kP p) (a.smooth.vectorDerivative f.L p x.val) y.val -
      a.smooth.four p x.val (f.L p) y.val (a.T p) -
      f.d p * (bilinear (f.chi p) x.val y.val + bilinear (f.kP p) x.val y.val) := by
  letI := tangent_finite A p
  let o := (Bel.BoundaryAlgebra.basisOfDim
    ((tangent_finrank (I := A) p).trans f.dimension_four)).orientation
  rw [f.mixed_product hp,f.acceleration_identity b hp o,a.smooth.four_swap_first x.val,
    f.mixed_time hp o x y]
  ring

end Curvature.Optical.Negative
