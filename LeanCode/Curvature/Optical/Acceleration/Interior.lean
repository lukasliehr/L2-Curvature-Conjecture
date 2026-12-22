import Curvature.Optical.Acceleration.Connection
import Curvature.Optical.Contraction

/-!
# Spatial derivative of the mixed acceleration on the open phase

For `st:fd096-1:acceleration-identity`, compute an equality on every
screen pair. The two derivatives of extensions in the L direction
cancel before restriction to a face. In particular any parallel frame
on that face is allowed.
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

open Contraction (curvatureMap)

theorem mixed_time (hp : p ∈ O) (o : Orientation ℝ (TangentSpace A p) Slot)
    (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.smooth.four p (f.L p) x.val y.val (a.T p) =
      -(1/2) * (bilinear (f.alpha p) x.val y.val +
        curvatureMap (f.screen.fibre p) o (f.rho p) (f.sigma p o) x y) := by
  letI := tangent_finite A p
  obtain ⟨e,he,ho⟩ := f.oriented_basis hp o
  obtain ⟨h₁,h₂⟩ := f.curvature_contraction hp he ho x y
  have hh : f.L p + f.B p = a.T p + a.T p := by
    change a.T p + f.V p + (a.T p - f.V p) = _
    abel
  have hadd (u v : TangentSpace A p) :
      a.smooth.mixed p x.val (f.L p) (u + v) =
        a.smooth.mixed p x.val (f.L p) u + a.smooth.mixed p x.val (f.L p) v := by
    simp only [SmoothMetric.mixed,map_add]
  have h := congrArg (fun z => a.metric p (a.smooth.mixed p x.val (f.L p) z) y.val) hh
  simp only [hadd,map_add,add_apply,h₁,h₂] at h
  rw [a.smooth.four_swap_first,a.smooth.lower_mixed]
  linarith only [h]

theorem acceleration_identity (b : Basis ι ℝ (ℝ × E)) (hp : p ∈ O)
    (o : Orientation ℝ (TangentSpace A p) Slot) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.screenDerivative b f.kappaBar p) x.val y.val =
      bilinear (f.screen.derivative b f.L f.kP p) x.val y.val +
      oneFormEquiv _ (f.kappaBar p) x.val * oneFormEquiv _ (f.kappaBar p) y.val +
      bilinear (f.kP p) ((f.screen.fibre p).sharpLeft (f.chi p) x.val) y.val -
      (1/2) * (bilinear (f.alpha p) x.val y.val +
        curvatureMap (f.screen.fibre p) o (f.rho p) (f.sigma p o) x y) -
      f.d p * (bilinear (f.chi p) x.val y.val + bilinear (f.kP p) x.val y.val) := by
  letI := tangent_finite A p
  obtain ⟨W,ho,hw,X,Y,hp',hX,hY,hx,hy⟩ := f.screen.local_pair hp x y
  have hc := congrArg (fun z => a.metric p z (Y p))
    (a.smooth.mixed_eq_commutator ho (f.phase.smooth_L.mono hw) hX.1 a.T_smooth.contMDiffOn hp')
  rw [← a.smooth.lower_mixed,map_sub,sub_apply,map_sub,sub_apply,
    f.acceleration_first b hp' hX hY,f.acceleration_second b hp' hX hY,
    f.acceleration_bracket hp' hX hY,hx,hy,f.mixed_time hp o x y,
    f.screen.orderedProduct_apply _ _ x y] at hc
  have hf : oneFormEquiv _ (f.kappaBar p) x.val =
      oneFormEquiv _ (f.kappa p) x.val - oneFormEquiv _ (f.v p) x.val := by
    rw [kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply]
  rw [hf]
  linarith only [hc]

end Curvature.Optical.Negative
