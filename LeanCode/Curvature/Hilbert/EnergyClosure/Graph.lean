import Curvature.Hilbert.EnergyGraph
import Curvature.Hilbert.Pairings

/-!
# The closed graph of value and differential

For `st:hilbert-a:identification`, first form the graph in the
product of the L⁶ and L² class spaces. Its closure is equivalent to
the single approximating sequence in the definition. Uniqueness of
the weak differential is a separate geometric input.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {T : Submodule ℝ (X → ℝ)} {D : T →ₗ[ℝ] (X → E)}
    {u u' : X → ℝ} {b b' : X → E} {S : ℝ}

theorem EnergyGraph.congr (h : EnergyGraph μ T D u b) (hu : u =ᵐ[μ] u') (hb : b =ᵐ[μ] b') :
    EnergyGraph μ T D u' b' := by
  obtain ⟨t,ht,ht'⟩ := h.approx
  exact ⟨h.value.ae_eq hu,h.differential.ae_eq hb,t,
    ht.congr (fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hu)),
    ht'.congr (fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hb))⟩

theorem EnergyGraph.neg (h : EnergyGraph μ T D u b) : EnergyGraph μ T D (-u) (-b) := by
  obtain ⟨t,ht,ht'⟩ := h.approx
  refine ⟨h.value.neg,h.differential.neg,fun n => -t n,?_,?_⟩
  · simpa only [Submodule.coe_neg, neg_sub_neg, eLpNorm_sub_comm u] using ht
  · simpa only [map_neg,neg_sub_neg,eLpNorm_sub_comm b] using ht'

/-- The two convergences in the graph are equivalent to convergence
of the sum of errors for the very same approximating sequence. -/
theorem EnergyGraph.iff_sum (hu : MemLp u 6 μ) (hb : MemLp b 2 μ) :
    EnergyGraph μ T D u b ↔ ∃ t : ℕ → T, Tendsto (fun n =>
      eLpNorm ((t n).val - u) 6 μ + eLpNorm (D (t n) - b) 2 μ) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨t,ht,ht'⟩ := h.approx
    exact ⟨t,by simpa only [zero_add] using ht.add ht'⟩
  · rintro ⟨t,ht⟩
    exact ⟨hu,hb,t,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) (fun _ => le_add_right le_rfl),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) (fun _ => le_add_left le_rfl)⟩

theorem ChainTests.graph (h : ChainTests μ T D) (t : T) : EnergyGraph μ T D t.val (D t) :=
  ⟨h.value t,h.differential t,fun _ => t,by simp,by simp⟩

/-- Uniform test inequality and uniqueness on the actual graph. -/
structure EnergyData (μ : Measure X) (T : Submodule ℝ (X → ℝ))
    (D : T →ₗ[ℝ] (X → E)) (S : ℝ) : Prop where
  tests : ChainTests μ T D
  nonneg : 0 ≤ S
  sobolev : ∀ t : T, (eLpNorm t.val 6 μ).toReal ≤ S * (eLpNorm (D t) 2 μ).toReal
  unique : ∀ u b b', EnergyGraph μ T D u b → EnergyGraph μ T D u b' → b =ᵐ[μ] b'

scoped instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace EnergyData

variable (h : EnergyData μ T D S)

def values : T →ₗ[ℝ] Lp ℝ 6 μ where
  toFun t := (h.tests.value t).toLp _
  map_add' t t' := MemLp.toLp_add (h.tests.value t) (h.tests.value t')
  map_smul' c t := MemLp.toLp_const_smul c (h.tests.value t)

def differentials : T →ₗ[ℝ] Lp E 2 μ where
  toFun t := (h.tests.differential t).toLp _
  map_add' t t' := by
    apply Lp.ext
    apply (h.tests.differential (t+t')).coeFn_toLp.trans
    rw [map_add]
    exact ((h.tests.differential t).coeFn_toLp.add (h.tests.differential t').coeFn_toLp).symm.trans
      (Lp.coeFn_add _ _).symm
  map_smul' c t := by
    apply Lp.ext
    apply (h.tests.differential (c • t)).coeFn_toLp.trans
    rw [map_smul]
    exact ((h.tests.differential t).coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

def pairs : T →ₗ[ℝ] Lp ℝ 6 μ × Lp E 2 μ := h.values.prod h.differentials

def closedGraph : Submodule ℝ (Lp ℝ 6 μ × Lp E 2 μ) := h.pairs.range.topologicalClosure

def closedRange : Submodule ℝ (Lp E 2 μ) := h.differentials.range.topologicalClosure

theorem mem_graph {a : Lp ℝ 6 μ} {c : Lp E 2 μ} :
    (a,c) ∈ h.closedGraph ↔ EnergyGraph μ T D a c := by
  change (a,c) ∈ closure (Set.range h.pairs) ↔ _
  have hv (t : ℕ → T) : Tendsto (fun n => h.values (t n)) atTop (𝓝 a) ↔
      Tendsto (fun n => eLpNorm ((t n).val - ⇑a) 6 μ) atTop (𝓝 0) := by
    have hh := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop)
      (fun n => (t n).val) (fun n => h.tests.value (t n)) _ (Lp.memLp a)
    rwa [Lp.toLp_coeFn] at hh
  have hd (t : ℕ → T) : Tendsto (fun n => h.differentials (t n)) atTop (𝓝 c) ↔
      Tendsto (fun n => eLpNorm (D (t n) - ⇑c) 2 μ) atTop (𝓝 0) := by
    have hh := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop)
      (fun n => D (t n)) (fun n => h.tests.differential (t n)) _ (Lp.memLp c)
    rwa [Lp.toLp_coeFn] at hh
  constructor
  · intro hm
    obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hm
    choose t he using hf
    rw [← funext he,nhds_prod_eq] at ht
    exact ⟨Lp.memLp _,Lp.memLp _,t,(hv t).mp ht.fst,(hd t).mp ht.snd⟩
  · intro hg
    obtain ⟨t,ht,ht'⟩ := hg.approx
    exact mem_closure_of_tendsto (((hv t).mpr ht).prodMk_nhds ((hd t).mpr ht'))
      (.of_forall fun n => ⟨t n,rfl⟩)

end EnergyData
end Curvature.Hilbert
