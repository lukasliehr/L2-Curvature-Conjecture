import Curvature.Graph.SmoothMap.Labels
import Curvature.Weighted.Elliptic.Operator

/-!
# Identification on each working patch

The first slot uses the classical derivative of the continuously
differentiable representative. The second uses the weak Hessian
on this patch. Identify both with the jets of the original
equivalence-class representative on the full chart target.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae operator_chart_any LocalScalar)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ)
    (i : Labels.Index S)

theorem input_jets (z : Rectangle.Domain (D.core.XSpace δ)) :
    let j := input S D he hr hd d hc i
    let u := D.core.reprX z.snd
    let c := label S i
    ∀ᵐ x ∂(patch S i).μ, j.e z x = (z.fst + u (c.symm x),Weighted.Elliptic.Operator.first c u x) ∧
      j.Q z x = Weighted.Elliptic.Operator.second c u x := by
  intro j u c
  have ha := Labels.label_atlas S i
  have hm := Labels.working_target S i
  let v := read S i (rep D hd d z.snd)
  have heq : v =ᵐ[(patch S i).μ] u ∘ c.symm :=
    ((chart_ae hg ha).mp (ae_restrict_of_ae (rep_ae D hd d z.snd))).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hm))
  have hs : ContDiffOn ℝ 1 v (working S i) :=
    (read_contDiff S D hd d i z.snd).mono hm
  have hv : LocalW2 (working S i) 2 v :=
    fun α hα => (chart_local S D hd d i z.snd).exists_deriv ⟨α,hα⟩
  have hu : LocalScalar 2 u := (D.core.memX_repr z.snd).1.1
  have hw := Weighted.Elliptic.Operator.weak_restrict hu ha (Ω := working S i) hm
  filter_upwards [heq,
    ae_all_iff.mpr fun k =>
      (Sobolev.hasWeakDeriv_of_contDiffOn hs (Sobolev.axis k)).eq_of_source (hw.weak k) heq,
    ae_all_iff.mpr fun l => ae_all_iff.mpr fun k =>
      (hv.weakTwo.hessian l k).eq_of_source (hw.hessian l k) heq] with x hx h₁ h₂
  exact ⟨Prod.ext (congrArg (z.fst + ·) hx) (Graph.axis_ext h₁),
    Graph.axis_ext fun l => Graph.axis_ext (h₂ l)⟩

end Curvature.Graph.SmoothMap
