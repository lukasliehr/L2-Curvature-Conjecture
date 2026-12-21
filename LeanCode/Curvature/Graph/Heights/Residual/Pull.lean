import Curvature.Graph.Heights.Residual.Chart
import Curvature.Graph.Heights.Translation

/-!
# A zero pulled back by a compact change of labels

For Lemma 28.24, the translated height satisfies the transformed
equation on the ball by the weak two-jet formula. The original
operator on the translated height is supported in the same ball
by locality, and hence is cancelled by the extension.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Graph.SmoothMap
noncomputable section

namespace Curvature.Graph.Heights
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (Index label working read)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} {D : JacobiData Y} {hd : δ ∈ Ico (-1/2:ℝ) 0}
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    {d : D.Member hg k} {U : Set (Rectangle.Domain (D.core.XSpace δ))}
    {F : Rectangle.Domain (D.core.XSpace δ) → d.atlas.Y δ}
    (e : Equation S D hd d U F) {s : ℝ} {u v : D.core.XSpace δ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Equation
open scoped Curvature.Graph.Heights.Conjugation Curvature.Weighted.Elliptic
open Conjugation (Params expression)
open Rectangle (pair)
variable (hc : E.Controlled g Λ) {a : X}

include e in
theorem zero_on_ball (hu : pair s u ∈ U) (hz : F (pair s u) = 0) :
    ∀ᵐ x ∂P.μ, e.A i (inputPoint S D hd d i s u x) (inputHessian S D hd d i u x) +
      e.B i (inputPoint S D hd d i s u x) = 0 := by
  have hh := (e.formula i s u hu).filter_mono (ae_mono (Measure.restrict_mono_set
    (volume : Measure X) P.subset_working))
  have h₀ : d.atlas.yRepr δ 0 =ᵐ[d.atlas.μ] 0 := by
    simpa only [zero_smul] using d.atlas.y_smul δ 0 0
  have he := (Weighted.Elliptic.chart_ae hg (Labels.label_atlas S i)).mp
    (ae_restrict_of_ae h₀)
  rw [hz] at hh
  exact hh.symm.trans (he.filter_mono (ae_mono (Measure.restrict_mono_set _ P.subset_target)))

theorem moved_zero (hu : pair s u ∈ U) (hz : F (pair s u) = 0) (ha : P.small a)
    (hw : ((s,a),P.pull D hd d a u) ∈ e.allowed P hc) :
    e.localOp P hc ((s,a),P.pull D hd d a u) = 0 := by
  apply Lp.ext
  refine (e.localOp_ae P hc hw).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  filter_upwards [P.move_ae ha (e.zero_on_ball P hu hz),ae_restrict_mem P.O.isOpen.measurableSet,
    P.pull_adjusted D hd d ha u] with x hx hx' hq
  dsimp only [expression,inputHessian]
  rw [P.pull_read D hd d ha u hx',P.pull_row D hd d ha u hx',hq]
  exact hx

theorem changed_root (hu : pair s u ∈ U) (hz : F (pair s u) = 0) (ha : P.small a)
    (hw : ((s,a),P.pull D hd d a u) ∈ e.allowed P hc)
    (hv : pair s (P.pull D hd d a u) ∈ U) :
    e.changed P hc ((s,a),P.pull D hd d a u) = 0 :=
  residual_root _ _ _ (e.moved_zero P hc hu hz ha hw)
    (e.on_support P hc hv hu hz (fun _ hy => P.pull_outside D hd d ha u hy))

end Equation
end Curvature.Graph.Heights
