import Curvature.Introduction.Development.PhysicalWindow
import Curvature.Introduction.Development.Slabs
import Curvature.Registration.FamilyParameters
import Curvature.Registration.BallFlow

/-!
# The physical cut in a registered strip

For Definition 125.10 and Lemma 125.11 (`st:fd188-1:strip-data`,
`st:fd188-1:strip`) retain the full original fibres in the development.
Construct the shifted cut with the time-cut atlas and the actual rescaled
metric. Its normal flow is the recorded flow, including at the endpoints.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion)
open TimeCut (restricted leafCharts leafManifold leafDiffeomorph)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
universe u v w z

-- The datum, models and spacetime are independent carriers.
set_option linter.checkUnivs false in
/-- Smooth-clock input and a nondegenerate interval from its window. -/
structure StripWindow (K v₀ : ℝ) where
  D : MaximalData.{u}
  E : Type v
  [add : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  H : Type w
  [model : TopologicalSpace H]
  M : Type z
  [topology : TopologicalSpace M]
  [charts : ChartedSpace H M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  [measurable : MeasurableSpace M]
  [borel : BorelSpace M]
  I : ModelWithCorners ℝ E H
  [manifold : IsManifold I ∞ M]
  J : Time.Forward
  g : BilinearField I M
  t : M → ℝ
  ι : D.M → M
  F : ℝ × D.M → M
  [levelCharts : ∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
  [levelSmooth : ∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
  dev : Development D I J g t ι F
  smooth : dev.Smooth
  U : Set J
  window : dev.PhysicalWindow K v₀ U
  a : J
  b : J
  left : a ∈ U
  right : b ∈ U
  lt : a < b
  r : ℝ
  scale : 0 < r

namespace StripWindow
attribute [instance] add space dim model topology charts hausdorff countable measurable borel
  manifold levelCharts levelSmooth

variable {K v₀ : ℝ} (W : StripWindow K v₀)

abbrev Original (u : W.J) := Leaf W.J.toDomain W.t u
def transport (u v : W.J) : W.Original u ≃ₘ^∞⟮S,S⟯ W.Original v :=
  (W.dev.slice u).symm.trans (W.dev.slice v)

theorem transport_apply (u v : W.J) (p : W.Original u) :
    (W.transport u v p).val = W.F (v.val,W.dev.product.label p.val) :=
  congrArg (fun x => W.F (v.val,x)) (W.dev.product.diffeo_symm_apply W.dev.space u p)

def d := (W.b.val-W.a.val)/W.r
theorem d_pos : 0 < W.d := div_pos (sub_pos.mpr W.lt) W.scale

def domain : Time.Domain := Time.Domain.closedInterval (show W.a.val < W.b.val from W.lt)
theorem within_domain : W.domain.carrier ⊆ W.J.carrier :=
  W.J.connected.out W.a.property W.b.property

abbrev Cut := TimeCut.Cut W.t W.domain
def chart := TimeCut.restrict W.dev.space (K := W.domain) W.within_domain
instance cutCharts : ChartedSpace (EuclideanHalfSpace 4) W.Cut := W.chart.charts
instance cutSmooth : IsManifold A ∞ W.Cut := W.chart.manifold

abbrev originalClock := restricted W.t W.domain
instance cutLeaves : ∀ s : W.domain, ChartedSpace X (Leaf W.domain W.originalClock s) :=
  leafCharts (t := W.t) (K := W.domain) (J := W.J.toDomain) W.within_domain
instance cutManifolds : ∀ s : W.domain, IsManifold S ∞ (Leaf W.domain W.originalClock s) :=
  leafManifold (t := W.t) (K := W.domain) (J := W.J.toDomain) W.within_domain

theorem unscaled :
    MaximalSlab (W.chart.metric W.g) W.domain W.originalClock W.a.val W.b.val
      (W.chart.temporalSpace W.dev.space W.within_domain).slab.orientation :=
  W.dev.maximal_slab W.smooth (show W.a.val < W.b.val from W.lt) W.within_domain

abbrev times := W.unscaled.times W.b.val W.scale
abbrev clock := MaximalSlab.scaleClock W.originalClock W.b.val W.r
abbrev metric := (W.r^2)⁻¹ • W.chart.metric W.g
abbrev Slice (s : W.times) := Leaf W.times W.clock s

instance scaledCharts : ∀ s : W.times, ChartedSpace X (W.Slice s) :=
  W.unscaled.scaleCharts W.b.val W.scale
instance scaledSmooth : ∀ s : W.times, IsManifold S ∞ (W.Slice s) :=
  W.unscaled.scaleManifold W.b.val W.scale

theorem slab :
    MaximalSlab W.metric W.times W.clock (-W.d) 0
      ((W.chart.temporalSpace W.dev.space W.within_domain).slab.orientation.rescale W.scale) := by
  have H := W.unscaled.rescale W.b.val W.scale
  rw [sub_self,zero_div,show (W.a.val - W.b.val) / W.r = -W.d by unfold d; ring] at H
  exact H

def past : W.times := ⟨-W.d,by rw [W.slab.interval]; exact left_mem_Icc.mpr (neg_nonpos.mpr W.d_pos.le)⟩
def cap : W.times := ⟨0,by rw [W.slab.interval]; exact right_mem_Icc.mpr (neg_nonpos.mpr W.d_pos.le)⟩

abbrev oldTime (s : W.times) : W.J :=
  W.domain.inclusion W.within_domain ((W.unscaled.index W.b.val W.scale).symm s)

theorem oldTime_val (s : W.times) : (W.oldTime s).val = W.b.val + W.r * s.val := rfl
theorem oldTime_mem (s : W.times) : W.oldTime s ∈ W.U :=
  W.window.interval.out W.left W.right ((W.unscaled.index W.b.val W.scale).symm s).property

theorem oldTime_past : W.oldTime W.past = W.a := by
  apply Subtype.ext
  change W.b.val + W.r * (-((W.b.val - W.a.val)/W.r)) = W.a.val
  have hr := W.scale
  field_simp
  ring

theorem oldTime_cap : W.oldTime W.cap = W.b := by
  apply Subtype.ext
  change W.b.val + W.r * 0 = W.b.val
  ring

def original (s : W.times) : W.Slice s ≃ₘ^∞⟮S,S⟯ W.Original (W.oldTime s) :=
  (W.unscaled.relabel W.b.val W.scale s).trans
    (leafDiffeomorph (t := W.t) (K := W.domain) (J := W.J.toDomain) W.within_domain _)

theorem original_apply (s : W.times) (p : W.Slice s) :
    (W.original s p).val = p.val.val :=
  congrArg Subtype.val (W.unscaled.relabel_apply W.b.val W.scale s p)

theorem flow_apply (s u : W.times) (p : W.Slice s) :
    (W.slab.flow s u p).val.val = W.F ((W.oldTime u).val,W.dev.product.label p.val.val) := by
  let i := W.unscaled.index W.b.val W.scale
  have h := W.dev.slab_flow W.smooth (show W.a.val < W.b.val from W.lt) W.within_domain
    (i.symm s) (i.symm u) (W.unscaled.relabel W.b.val W.scale s p)
  have he := W.unscaled.flow_scale W.b.val W.scale s u p
  rw [← W.unscaled.relabel_apply W.b.val W.scale u (W.slab.flow s u p)]
  refine (congrArg (fun q => q.val.val) he).trans ?_
  rw [W.unscaled.relabel_apply] at h
  exact h

theorem flow_transport (s u : W.times) (p : W.Slice s) :
    W.original u (W.slab.flow s u p) =
      W.transport (W.oldTime s) (W.oldTime u) (W.original s p) := by
  apply Subtype.ext
  rw [W.original_apply,W.transport_apply,W.original_apply,W.flow_apply]

end StripWindow
end Curvature.Registration
