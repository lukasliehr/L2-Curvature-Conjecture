import Curvature.Hilbert.EnergyClosure.Graph

/-!
# Energy elements as a subspace of actual scalar classes

In `st:hilbert-a:identification`, uniqueness makes the first projection
of the graph injective. This supplies the differential as a linear map
on its range before defining the inner product.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {T : Submodule ℝ (X → ℝ)} {D : T →ₗ[ℝ] (X → E)} {S : ℝ}

namespace EnergyData
variable (h : EnergyData μ T D S)

theorem estimate (t : T) : ‖h.values t‖ ≤ S * ‖h.differentials t‖ := by
  change ‖(h.tests.value t).toLp _‖ ≤ S * ‖(h.tests.differential t).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact h.sobolev _

theorem closed_estimate (z : h.closedGraph) : ‖z.val.1‖ ≤ S * ‖z.val.2‖ := by
  have hc : IsClosed {y : Lp ℝ 6 μ × Lp E 2 μ | ‖y.1‖ ≤ S * ‖y.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  exact closure_minimal (s := Set.range h.pairs) (by rintro _ ⟨t,rfl⟩; exact h.estimate t) hc
    z.property

def projection : h.closedGraph →ₗ[ℝ] Lp ℝ 6 μ :=
  (LinearMap.fst ℝ _ _).comp h.closedGraph.subtype

theorem projection_injective : Function.Injective h.projection := by
  intro z w he
  change z.val.1 = w.val.1 at he
  have hz : EnergyGraph μ T D z.val.1 z.val.2 := h.mem_graph.mp z.property
  have hw : EnergyGraph μ T D w.val.1 w.val.2 := h.mem_graph.mp w.property
  rw [he] at hz
  exact Subtype.ext (Prod.ext he (Lp.ext (h.unique _ _ _ hz hw)))

end EnergyData

/-- Only the L⁶ class is stored. The type has its own norm rather than
the subspace norm from L⁶. -/
def EnergySpace (h : EnergyData μ T D S) := ↥h.projection.range

namespace EnergySpace

variable {h : EnergyData μ T D S}

instance : AddCommGroup (EnergySpace h) :=
  inferInstanceAs (AddCommGroup ↥h.projection.range)

instance : Module ℝ (EnergySpace h) :=
  inferInstanceAs (Module ℝ ↥h.projection.range)

def toGraph (h : EnergyData μ T D S) : EnergySpace h ≃ₗ[ℝ] h.closedGraph :=
  (LinearEquiv.ofInjective h.projection h.projection_injective).symm

def value (u : EnergySpace h) : Lp ℝ 6 μ :=
  (show ↥h.projection.range from u).val

def differential (u : EnergySpace h) : Lp E 2 μ := (toGraph h u).val.2

def valueₗ (h : EnergyData μ T D S) : EnergySpace h →ₗ[ℝ] Lp ℝ 6 μ :=
  h.projection.range.subtype

def differentialₗ (h : EnergyData μ T D S) : EnergySpace h →ₗ[ℝ] Lp E 2 μ :=
  (LinearMap.snd ℝ _ _).comp (h.closedGraph.subtype.comp (toGraph h).toLinearMap)

theorem value_injective : Function.Injective (value (h := h)) :=
  fun _ _ he => Subtype.ext he

@[ext] theorem ext {u v : EnergySpace h} (he : u.value = v.value) : u = v :=
  value_injective he

theorem toGraph_value (u : EnergySpace h) : (toGraph h u).val.1 = u.value :=
  LinearEquiv.ofInjective_symm_apply h.projection u

theorem graph (u : EnergySpace h) : EnergyGraph μ T D u.value u.differential := by
  rw [← toGraph_value u]
  exact h.mem_graph.mp (toGraph h u).property

theorem value_bound (u : EnergySpace h) : ‖u.value‖ ≤ S * ‖u.differential‖ := by
  rw [← toGraph_value u]
  exact h.closed_estimate (toGraph h u)

theorem differential_injective : Function.Injective (differential (h := h)) := by
  intro u v he
  have hd : (u-v).differential = 0 := by
    change differentialₗ h (u-v) = _
    rw [map_sub]
    exact sub_eq_zero.mpr he
  have hb := (u-v).value_bound
  rw [hd,norm_zero,mul_zero] at hb
  have hv := norm_le_zero_iff.mp hb
  change valueₗ h (u-v) = 0 at hv
  rw [map_sub] at hv
  exact ext (sub_eq_zero.mp hv)

variable {f : X → ℝ} {b : X → E}

/-- The differential is fixed by the L⁶ class for any representative. -/
theorem differential_ae (u : EnergySpace h) (hf : ⇑u.value =ᵐ[μ] f)
    (hg : EnergyGraph μ T D f b) : ⇑u.differential =ᵐ[μ] b :=
  h.unique _ _ _ (u.graph.congr hf EventuallyEq.rfl) hg

theorem graph_iff (h : EnergyData μ T D S) :
    EnergyGraph μ T D f b ↔
      ∃ u : EnergySpace h, ⇑u.value =ᵐ[μ] f ∧ ⇑u.differential =ᵐ[μ] b := by
  constructor
  · intro hg
    have hz := h.mem_graph.mpr
      (hg.congr hg.value.coeFn_toLp.symm hg.differential.coeFn_toLp.symm)
    let u : EnergySpace h := ⟨hg.value.toLp _,⟨⟨_,hz⟩,rfl⟩⟩
    have hu : ⇑u.value =ᵐ[μ] f := hg.value.coeFn_toLp
    exact ⟨u,hu,u.differential_ae hu hg⟩
  · rintro ⟨u,hu,hb⟩
    exact u.graph.congr hu hb

theorem value_iff (h : EnergyData μ T D S) (a : Lp ℝ 6 μ) :
    (∃ u : EnergySpace h, u.value = a) ↔ ∃ b, EnergyGraph μ T D a b := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,u.graph⟩
  · rintro ⟨b,hb⟩
    obtain ⟨u,hu,_⟩ := (graph_iff h).mp hb
    exact ⟨u,Lp.ext hu⟩

def test (h : EnergyData μ T D S) : T →ₗ[ℝ] EnergySpace h :=
  h.values.codRestrict h.projection.range (fun t =>
    ⟨⟨h.pairs t,h.pairs.range.le_topologicalClosure (LinearMap.mem_range_self _ t)⟩,rfl⟩)

theorem test_value (h : EnergyData μ T D S) (t : T) : (test h t).value = h.values t := rfl

theorem test_value_ae (h : EnergyData μ T D S) (t : T) : ⇑(test h t).value =ᵐ[μ] t.val :=
  (h.tests.value t).coeFn_toLp

theorem test_differential_ae (h : EnergyData μ T D S) (t : T) :
    ⇑(test h t).differential =ᵐ[μ] D t :=
  (test h t).differential_ae (test_value_ae h t) (h.tests.graph t)

theorem test_differential (h : EnergyData μ T D S) (t : T) :
    (test h t).differential = h.differentials t :=
  Lp.ext ((test_differential_ae h t).trans (h.tests.differential t).coeFn_toLp.symm)

end EnergySpace
end Curvature.Hilbert
