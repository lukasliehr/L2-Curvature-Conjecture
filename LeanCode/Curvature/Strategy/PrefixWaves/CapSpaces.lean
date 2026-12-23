import Curvature.Strategy.CapSpaces.ClosedGraph

/-!
# The two descriptions of the cap spaces on every slice

For `depth:annular-wave`. The complex slice spaces and seminorms of `st:fd039-1:cap-spaces` for the
metric `g(t)` consist of the pairs in `E₀` and `E_*` of `st:restart:completed-wave:spaces`, with the
sizes `D₁(t)` and `D₂(t) + ηZ₀(t)`. The pairs in both spaces are those of `E₀ ∩ E_*`, and the sum
norms agree. The coordinate norms agree as well. All statements hold at every single time of the
interval `[0,S]`, the caps included, with the comparison factors of the whole interval.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Strategy.PrefixWaves

open Chart (Form)
open CapSpaces
open Restart.Completed

local notation "X" => Sobolev.Domain 3

variable {η : Ioc (0:ℝ) 1}

/-- The pair of classes of an element of `E₀`. -/
theorem energyPair_coe (u : Energy) : ((energyPair u).1 : X → ℂ) = u.fst.value ∧
    ((energyPair u).2 : X → ℂ) = u.snd := by
  refine ⟨?_,rfl⟩
  change ((valueL u.fst : Sobolev.Homogeneous.L6 ℂ) : X → ℂ) = _
  rw [valueL_apply]

/-- The pair of classes of an element of `E_*`. -/
theorem graphPair_coe (u : Graph η) : ((graphPair u).1 : X → ℂ) = (Graph.position u).value ∧
    ((graphPair u).2 : X → ℂ) = (Graph.velocity u).value := by
  constructor
  · change ((valueL (Graph.position u) : Sobolev.Homogeneous.L6 ℂ) : X → ℂ) = _
    rw [valueL_apply]
  · change ((valueL (Graph.velocity u) : Sobolev.Homogeneous.L6 ℂ) : X → ℂ) = _
    rw [valueL_apply]

/-- Two elements of `E₀` and `E_*` with the same pair of classes form an element of `E₀ ∩ E_*`. -/
theorem inter_mem {u : Energy} {w : Graph η} (h : energyPair u = graphPair w) :
    WithLp.toLp 1 (u,w) ∈ interSpace η := by
  have h₁ := congrArg (fun z : Pair ℂ => (z.1 : X → ℂ)) h
  have h₂ := congrArg (fun z : Pair ℂ => (z.2 : X → ℂ)) h
  simp only [(energyPair_coe u).1,(energyPair_coe u).2,(graphPair_coe w).1,
    (graphPair_coe w).2] at h₁ h₂
  refine ⟨Subtype.val_injective (Lp.ext (.of_eq h₁)),?_⟩
  change (u.snd : X → ℂ) =ᵐ[volume] (valueL (Graph.velocity w) : Sobolev.Homogeneous.L6 ℂ)
  rw [valueL_apply]
  exact .of_eq h₂

/-- The two components of an element of `E₀ ∩ E_*` have the same pair of classes. -/
theorem inter_pair (u : Inter η) : energyPair u.1.fst = graphPair u.1.snd := by
  refine Prod.ext (congrArg (fun v => (valueL v).1) u.2.1) (AEEqFun.ext ?_)
  exact u.2.2

variable {g : ℝ → X → Form X} {S Q : ℝ}

/-- The complex cap spaces and norms of the slice `g(t)` are those of the completed wave spaces, at
every single time `t` in `[0,S]`. -/
theorem cap_spaces (h : LeafMetrics g 0 S Q) (hL : slopeSup g S < ⊤) (η : Ioc (0:ℝ) 1)
    (t : Icc 0 S) :
    ((∀ z : Pair ℂ, z ∈ firstSpace ℂ (leafMetric h t) ↔ ∃ u : Energy, energyPair u = z) ∧
      ∀ u : Energy, firstSize (leafMetric h t) (energyPair u) = sizeOne (g t) u ∧
        firstSize LeafMetric.euclid (energyPair u) = ENNReal.ofReal ‖u‖) ∧
    ((∀ z : Pair ℂ, z ∈ graphSpace ℂ (leafMetric h t) ↔ ∃ u : Graph η, graphPair u = z) ∧
      ∀ u : Graph η, graphSize η (leafMetric h t) (graphPair u) =
          sizeTwo (g t) u + ENNReal.ofReal η * sizeZ (g t) (Graph.position u) ∧
        graphSize η LeafMetric.euclid (graphPair u) = ENNReal.ofReal ‖u‖) ∧
    (∀ z : Pair ℂ, z ∈ firstSpace ℂ (leafMetric h t) ⊓ graphSpace ℂ (leafMetric h t) ↔
        ∃ u : Inter η, energyPair u.1.fst = z ∧ graphPair u.1.snd = z) ∧
      ∀ u : Inter η, firstSize (leafMetric h t) (energyPair u.1.fst) +
          graphSize η (leafMetric h t) (graphPair u.1.snd) = sizeOne (g t) u.1.fst +
            (sizeTwo (g t) u.1.snd + ENNReal.ofReal η * sizeZ (g t) (Graph.position u.1.snd)) ∧
        firstSize LeafMetric.euclid (energyPair u.1.fst) +
          graphSize η LeafMetric.euclid (graphPair u.1.snd) = ENNReal.ofReal ‖u‖ := by
  rw [slopeSup_eq h] at hL
  have hG : SliceMetric (leafMetric h t).form Q (metricSlope g 0 S).toReal := h.slice hL t.2
  refine ⟨⟨fun z => mem_first_iff hG,fun u => ⟨(energyPair_mem hG u).2,energyPair_euclid u⟩⟩,
    ⟨fun z => mem_graph_iff hG η,fun u => ⟨(graphPair_mem hG u).2,graphPair_euclid u⟩⟩,
    fun z => ⟨fun hz => ?_,?_⟩,fun u => ⟨?_,?_⟩⟩
  · obtain ⟨u,hu⟩ := (mem_first_iff hG).mp hz.1
    obtain ⟨w,hw⟩ := (mem_graph_iff hG η).mp hz.2
    exact ⟨⟨WithLp.toLp 1 (u,w),inter_mem (hu.trans hw.symm)⟩,hu,hw⟩
  · rintro ⟨u,h₁,h₂⟩
    exact ⟨(mem_first_iff hG).mpr ⟨_,h₁⟩,(mem_graph_iff hG η).mpr ⟨_,h₂⟩⟩
  · rw [(energyPair_mem hG _).2,(graphPair_mem hG _).2]
    rfl
  · rw [energyPair_euclid,graphPair_euclid,inter_norm,
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]

end Curvature.Strategy.PrefixWaves
