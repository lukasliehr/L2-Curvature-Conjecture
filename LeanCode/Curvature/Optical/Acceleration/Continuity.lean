import Curvature.Optical.ClosedData.Extensions
import Curvature.Optical.ClosedData.Vector

/-!
# The acceleration identity in local coordinates through the time caps

Use the ambient connection on the projected extensions. Work with
R(X,L)T until after the limiting argument. This avoids any regularity
hypothesis on a pointwise choice of orientation or of frame.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "D" => ℝ × E
local notation "W" => cylinder a c E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def gradOneIn (χ : OpenPartialHomeomorph M E) (F : D → Lin D ℝ) (z u v : D) : ℝ :=
  fderivWithin ℝ F W z u v - F z (d.Γ χ z u v)

def gradTwoIn (χ : OpenPartialHomeomorph M E) (K : D → Form D) (z w u v : D) : ℝ :=
  fderivWithin ℝ K W z w u v - (K z (d.Γ χ z w u) v + K z u (d.Γ χ z w v))

def accelerationError (χ : OpenPartialHomeomorph M E) (z u v : D) : ℝ :=
  d.gradOneIn χ (d.kappaBarIn χ) z u v -
    (d.gradTwoIn χ (d.kPIn χ) z (d.LIn χ z) u v +
    d.kappaBarIn χ z u * d.kappaBarIn χ z v +
    d.kPIn χ z (d.covIn χ (d.LIn χ) z u) v -
    d.metricIn χ z (d.curvatureOpIn χ z u (d.LIn χ z) (d.TIn χ z)) v -
    d.dIn χ z * (d.chiIn χ z u v + d.kPIn χ z u v))

theorem curvatureOpIn_continuous (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) :
    ContinuousWithinAt (d.curvatureOpIn χ) W (coords χ p) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨U,g,hm,hg,he⟩ := d.metricIn_germ hχ hp hx
  have hc := (Chart.contDiffOn_curvatureOp hg.isOpen hg.smooth_christoffel).continuousOn
  refine ((hc.continuousAt (hg.isOpen.mem_nhds hm)).continuousWithinAt).congr_of_eventuallyEq_of_mem
    ?_ (mem hp.1)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hg.isOpen.mem_nhds hm)]
    with y hy hy' using d.curvatureOpIn_eq ⟨hy,hy'⟩ hg he

theorem accelerationError_continuous (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : D) :
    ContinuousWithinAt (fun z => d.accelerationError χ z (d.projIn χ z u) (d.projIn χ z v))
      W (coords χ p) := by
  have hz : coords χ p ∈ W := mem hp.1.1
  have hP := ((d.projIn_ext hχ hp hx).regular hz).continuousWithinAt
  have hu := hP.clm_apply (continuousWithinAt_const (b := u))
  have hv := hP.clm_apply (continuousWithinAt_const (b := v))
  have hL := ((d.LIn_ext hχ hp hx).regular hz).continuousWithinAt
  have hT := ((d.TIn_ext hχ hp.1 hx).regular hz).continuousWithinAt
  have hR := d.curvatureOpIn_continuous hχ hp.1 hx
  have hg := ((d.metricIn_ext hχ hp.1 hx).regular hz).continuousWithinAt
  have hc := ((d.Γ_ext hχ hp.1 hx).regular hz).continuousWithinAt
  have hd := ((d.dIn_ext hχ hp hx).regular hz).continuousWithinAt
  have hh := ((d.chiIn_ext hχ hp hx).regular hz).continuousWithinAt
  have hD := ((d.covIn_ext hχ hp.1 hx (d.LIn_ext hχ hp hx)).regular hz).continuousWithinAt
  have hK := ((d.kPIn_ext hχ hp hx).regular hz).continuousWithinAt
  have hF := ((d.kappaBarIn_ext hχ hp hx).regular hz).continuousWithinAt
  have hK' := (((d.kPIn_ext hχ hp hx).derivative (unique d.lt)).regular hz).continuousWithinAt
  have hF' := (((d.kappaBarIn_ext hχ hp hx).derivative (unique d.lt)).regular hz).continuousWithinAt
  have h₁ := ((hF'.clm_apply hu).clm_apply hv).sub (hF.clm_apply ((hc.clm_apply hu).clm_apply hv))
  have h₂ := (((hK'.clm_apply hL).clm_apply hu).clm_apply hv).sub
    (((hK.clm_apply ((hc.clm_apply hL).clm_apply hu)).clm_apply hv).add
      ((hK.clm_apply hu).clm_apply ((hc.clm_apply hL).clm_apply hv)))
  have h₃ := (hF.clm_apply hu).mul (hF.clm_apply hv)
  have h₄ := (hK.clm_apply (hD.clm_apply hu)).clm_apply hv
  have h₅ := (hg.clm_apply (((hR.clm_apply hu).clm_apply hL).clm_apply hT)).clm_apply hv
  have h₆ := hd.mul (((hh.clm_apply hu).clm_apply hv).add ((hK.clm_apply hu).clm_apply hv))
  exact h₁.sub ((((h₂.add h₃).add h₄).sub h₅).sub h₆)

end Curvature.Optical.ClosedData
