import Curvature.Optical.ClosedData.Extensions
import Curvature.Optical.ParallelFrame.RaySup.Basic

/-!
# Fields read at the caps by continuity

For `st:fd109-3:face`. A field on the open cylinder `(0,S) × ℝ²` is extended to both caps by its
limits. If it has local smooth extensions at every point of the closed cylinder, then the extended
field is smooth up to the caps. Identities of continuous fields pass from the open cylinder to the
caps.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X)
open RaySup (strip)
open Coarea (ExtendsAt)

/-- The open cylinder. -/
def openStrip (S : ℝ) : Set (ℝ × X) := Ioo 0 S ×ˢ univ

variable {S : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ × X → V}
    {z : ℝ × X}

theorem openStrip_open : IsOpen (openStrip S) := isOpen_Ioo.prod isOpen_univ

theorem openStrip_sub : openStrip S ⊆ strip S := prod_mono Ioo_subset_Icc_self Subset.rfl

theorem strip_closure (hS : 0 < S) : strip S ⊆ closure (openStrip S) := by
  rw [openStrip,closure_prod_eq,closure_Ioo hS.ne,closure_univ]
  exact Subset.rfl

theorem strip_unique (hS : 0 < S) : UniqueDiffOn ℝ (strip S) :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

theorem strip_nhds (hz : z ∈ openStrip S) : strip S ∈ 𝓝 z :=
  mem_of_superset (openStrip_open.mem_nhds hz) openStrip_sub

omit [NormedSpace ℝ V] in
/-- Continuous fields which agree on the open cylinder agree at the caps. -/
theorem eqOn_strip (hS : 0 < S) (hf : ContinuousOn f (strip S)) (hg : ContinuousOn g (strip S))
    (h : EqOn f g (openStrip S)) : EqOn f g (strip S) :=
  h.of_subset_closure hf hg openStrip_sub (strip_closure hS)

/-- An inequality between continuous functions passes to the caps. -/
theorem le_strip (hS : 0 < S) {u w : ℝ × X → ℝ} (hu : ContinuousOn u (strip S))
    (hw : ContinuousOn w (strip S)) (h : ∀ z ∈ openStrip S, u z ≤ w z) :
    ∀ z ∈ strip S, u z ≤ w z := by
  intro z hz
  have : (𝓝[openStrip S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (strip_closure hS hz)
  exact le_of_tendsto_of_tendsto ((hu z hz).mono openStrip_sub) ((hw z hz).mono openStrip_sub)
    (eventually_mem_nhdsWithin.mono h)

/-- The field with its limits from the open cylinder at the caps. -/
def closed (S : ℝ) (f : ℝ × X → V) : ℝ × X → V := extendFrom (openStrip S) f

omit [NormedSpace ℝ V] in
theorem closed_eq (hS : 0 < S) (hz : z ∈ strip S) (hg : ContinuousWithinAt g (strip S) z)
    (h : f =ᶠ[𝓝[openStrip S] z] g) : closed S f z = g z :=
  extendFrom_eq (strip_closure hS hz) ((hg.mono openStrip_sub).tendsto.congr' h.symm)

omit [NormedSpace ℝ V] in
theorem closed_eqOn (hS : 0 < S) (hg : ContinuousOn g (strip S)) (h : EqOn f g (openStrip S)) :
    EqOn (closed S f) g (strip S) := fun z hz =>
  closed_eq hS hz (hg z hz) (eventually_mem_nhdsWithin.mono h)

/-- A local smooth extension of the open field is one of the closed field. -/
theorem closed_extends (hS : 0 < S) (hg : ExtendsAt ∞ (strip S) z g)
    (h : f =ᶠ[𝓝[openStrip S] z] g) : ExtendsAt ∞ (strip S) z (closed S f) := by
  obtain ⟨k,D,ho,hm,hk,he⟩ := hg
  obtain ⟨W,hW,hzW,hw⟩ := mem_nhdsWithin.mp h
  refine ⟨k,D ∩ W,ho.inter hW,⟨hm,hzW⟩,hk.mono inter_subset_left,fun y hy => ?_⟩
  refine (closed_eq hS hy.1 (hk.continuousOn.continuousAt
    (ho.mem_nhds hy.2.1)).continuousWithinAt ?_).symm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((ho.inter hW).mem_nhds hy.2)]
    with w h₁ h₂ using (hw ⟨h₂.2,h₁⟩).trans (he ⟨openStrip_sub h₁,h₂.1⟩).symm

/-- Local smooth extensions of an open field glue to a smooth field on the closed cylinder. -/
theorem closed_smooth (hS : 0 < S)
    (h : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧ f =ᶠ[𝓝[openStrip S] z] g) :
    ContDiffOn ℝ ∞ (closed S f) (strip S) := fun z hz => by
  obtain ⟨g,hg,he⟩ := h z hz
  exact (closed_extends hS hg he).regular hz

/-- The closed field has the given values on the open cylinder. -/
theorem closed_inner (h : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧
    f =ᶠ[𝓝[openStrip S] z] g) (hz : z ∈ openStrip S) : closed S f z = f z := by
  obtain ⟨g,hg,he⟩ := h z (openStrip_sub hz)
  have hS : 0 < S := hz.1.1.trans hz.1.2
  exact (closed_eq hS (openStrip_sub hz) ((hg.regular (openStrip_sub hz)).continuousWithinAt)
    he).trans (he.eq_of_nhdsWithin hz).symm

omit [NormedSpace ℝ V] in
/-- A continuous field which is constant near a point of the open cylinder has this value. -/
theorem value_strip (hS : 0 < S) (hz : z ∈ strip S) (hf : ContinuousWithinAt f (strip S) z) {c : V}
    (h : ∀ᶠ w in 𝓝[openStrip S] z, f w = c) : f z = c := by
  have : (𝓝[openStrip S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (strip_closure hS hz)
  exact tendsto_nhds_unique (hf.mono openStrip_sub)
    (tendsto_const_nhds.congr' (h.mono fun _ hw => hw.symm))

end Curvature.Optical.FixedFace.Traces
