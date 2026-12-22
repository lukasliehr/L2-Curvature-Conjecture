import Curvature.Optical.Acceleration.Pair

/-!
# Mixed derivatives of the time normal

Compute all three terms of R(L,X)T on arbitrary screen extensions.
The same projected derivative of X occurs in the first term and
in the bracket. This cancellation avoids any extension requirement
for a frame that was originally given only on the face.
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

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem act_of_neg {u v : I × M → ℝ} (he : u =ᶠ[𝓝 p] -v)
    (Z : TangentField (ℝ × E) (I × M)) : act Z u p = -act Z v p := by
  have hc : act Z u p = act Z (-v) p :=
    DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (Z p)
  rw [hc,act,mvfderiv_neg,neg_apply]
  rfl

variable (b : Basis ι ℝ (ℝ × E))

theorem acceleration_first (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov f.L (a.smooth.cov X a.T) p) (Y p) =
      -bilinear (f.screen.derivative b f.L f.kP p) (X p) (Y p) -
        bilinear (f.kP p) (f.screen.vectorDerivative f.L X p) (Y p) -
        oneFormEquiv _ (f.kappa p) (X p) * oneFormEquiv _ (f.kappaBar p) (Y p) := by
  letI := tangent_finite A p
  have he : (fun q => a.metric q (a.smooth.cov X a.T q) (Y q)) =ᶠ[𝓝 p]
      -(fun q => value (f.kP q) ![X q,Y q]) := by
    filter_upwards [ho.eventually_mem hp] with q hq
    letI := tangent_finite A q
    rw [Pi.neg_apply,value_two]
    exact f.derivative_T_kP _ _ (hX.2 q hq) (hY.2 q hq)
  have hc : act f.L (fun q => a.metric q (a.smooth.cov X a.T q) (Y q)) p =
      -act f.L (fun q => value (f.kP q) ![X q,Y q]) p := act_of_neg he f.L
  rw [(a.smooth.isLeviCivitaOn ho).compatible (f.phase.smooth_L.mono hw)
    (a.smooth.cov_smooth ho hX.1 a.T_smooth.contMDiffOn) hY.1 p hp,
    f.acceleration_slot hp hX hY] at hc
  rw [f.screen.derivative_two hp (f.isForm_kP b) hX hY]
  linarith only [hc]

theorem acceleration_second (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov X (a.smooth.cov f.L a.T) p) (Y p) =
      -bilinear (f.screen.screenDerivative b f.kappaBar p) (X p) (Y p) -
        f.d p * (bilinear (f.chi p) (X p) (Y p) + bilinear (f.kP p) (X p) (Y p)) := by
  letI := tangent_finite A p
  have he : (fun q => a.metric q (a.smooth.cov f.L a.T q) (Y q)) =ᶠ[𝓝 p]
      -(fun q => oneFormEquiv _ (f.kappaBar q) (Y q)) := by
    filter_upwards [ho.eventually_mem hp] with q hq
    exact f.derivative_T_F (hw hq) _ (hY.2 q hq)
  have hc : act X (fun q => a.metric q (a.smooth.cov f.L a.T q) (Y q)) p =
      -act X (fun q => oneFormEquiv _ (f.kappaBar q) (Y q)) p := act_of_neg he X
  rw [(a.smooth.isLeviCivitaOn ho).compatible hX.1
    (a.smooth.cov_smooth ho (f.phase.smooth_L.mono hw) a.T_smooth.contMDiffOn) hY.1 p hp,
    f.acceleration_normal hp hX hY] at hc
  rw [f.screen.gradient_apply b f.kappaBar X (hX.2 p hp),
    f.screen.derivative_one hp (f.isForm_kappaBar b) hY]
  linarith only [hc]

theorem acceleration_bracket (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov (mlieBracket A f.L X) a.T p) (Y p) =
      -bilinear (f.kP p) (f.screen.vectorDerivative f.L X p) (Y p) +
        bilinear (f.screen.orderedProduct f.chi f.kP p) (X p) (Y p) -
        oneFormEquiv _ (f.v p) (X p) * oneFormEquiv _ (f.kappaBar p) (Y p) := by
  letI := tangent_finite A p
  let x : (f.screen.fibre p).plane := ⟨_,hX.2 p hp⟩
  let y : (f.screen.fibre p).plane := ⟨_,hY.2 p hp⟩
  have hm : f.screen.vectorDerivative f.L X p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  have hn := (f.screen.validAt (hw hp)).sharpLeft_mem (f.chi p) (X p)
  have hl : a.metric p (a.smooth.vectorDerivative a.T p (f.L p)) (Y p) =
      -oneFormEquiv _ (f.kappaBar p) (Y p) := f.derivative_T_F (hw hp) _ y.property
  rw [SmoothMetric.cov, f.L_bracket_screen hp hX, f.screen.orderedProduct_apply _ _ x y,
    map_add,map_sub,map_smul,map_add,add_apply,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    f.derivative_T_kP _ _ hm y.property,f.derivative_T_kP _ _ hn y.property,hl]
  ring

end Curvature.Optical.Negative
