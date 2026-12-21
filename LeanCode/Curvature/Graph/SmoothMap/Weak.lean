import Curvature.Graph.SmoothMap.Labels
import Curvature.Graph.SmoothMap.Rows

/-!
# The clock-shifted height as a weak graph

The label representative is continuously differentiable. Its weak
Hessian has fourth power on the full working chart. Adding a
constant clock leaves this same second derivative, and the two
orders of the Hessian slots agree almost everywhere.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Sobolev (axis)

def height (i : Labels.Index S) (z : Rectangle.Domain (D.core.XSpace δ)) : X → ℝ :=
  fun x => z.fst + read S i (rep D hd d z.snd) x

theorem height_smooth (i : Labels.Index S) (z : Rectangle.Domain (D.core.XSpace δ)) :
    ContDiffOn ℝ 1 (height S D hd d i z) (working S i) :=
  contDiffOn_const.add ((read_contDiff S D hd d i z.snd).mono (Labels.working_target S i))

theorem input_height (i : Labels.Index S) (z : Rectangle.Domain (D.core.XSpace δ))
    (x : X) (_hx : x ∈ working S i) :
    (input S D he hr hd d hc i).e z x =
      (height S D hd d i z x,fderiv ℝ (height S D hd d i z) x) := by
  rw [input_e]
  unfold height
  rw [fderiv_const_add]

private def entry (i j : Fin 3) : Hess →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (axis j)).comp (ContinuousLinearMap.apply ℝ Slope (axis i))

theorem weak_height (i : Labels.Index S) (z : Rectangle.Domain (D.core.XSpace δ)) :
    WeakTwo (working S i) 4 (height S D hd d i z) (fderiv ℝ (height S D hd d i z))
      ((input S D he hr hd d hc i).Q z) := by
  let Ω := working S i
  let f := read S i (rep D hd d z.snd)
  let r := input S D he hr hd d hc i
  have hw : LocalW2 Ω 2 f := fun α hα =>
    (chart_local S D hd d i z.snd).exists_deriv ⟨α,hα⟩
  refine ⟨WeakOne.classical (height_smooth S D hd d i z),?_,?_⟩
  · intro j k K hK _
    exact ((r.Q_mem z).2.continuousLinearMap_comp (entry j k)).mono_measure
      (Measure.restrict_mono_set _ hK)
  intro j k
  have h₀ := (WeakTwo.classical (Ω := Ω) (p := 4)
    (contDiffOn_const (c := z.fst))).hessian j k
  have h := h₀.add (hw.weakTwo.hessian j k)
  refine h.congr EventuallyEq.rfl (.of_forall fun x => ?_)
  have hc : fderiv ℝ (fun _ : X => z.fst) = (fun _ => 0) := funext fun _ => fderiv_const_apply _
  dsimp only
  rw [hc,fderiv_const_apply,zero_apply,zero_apply,zero_add]
  rfl

theorem input_symmetric (i : Labels.Index S) (z : Rectangle.Domain (D.core.XSpace δ)) :
    ∀ᵐ x ∂(patch S i).μ, ∀ v w,
      (input S D he hr hd d hc i).Q z x v w = (input S D he hr hd d hc i).Q z x w v :=
  (weak_height S D he hr hd d hc i z).symmetric

end Curvature.Graph.SmoothMap
