import Curvature.ProductSlab.Evolution.Waves

/-!
# The evolution operators of the homogeneous wave equation

Theorem `st:restart:completed-wave:evolution` (3). For zero source let `U(t,s)z` be the pair
`(φ,Tφ)(t)` of the wave with the pair z at the time s. On `E₀`, on `E_*` and on their intersection
with the sum norm these are bounded isomorphisms with the composition law and the inverse `U(s,t)`,
and `(t,s) ↦ U(t,s)z` is continuous. The norms are at most `CΛ^{5/2}`, `3C(C_Λ(1+L))²` and the
larger one of the two. On the intersection the two components are the waves in the two classes,
which coincide by uniqueness.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (Energy Graph Inter interSpace inter_norm valueL valueL_apply)
open Wave.Normal

section Components

variable {θ : Ioc (0:ℝ) 1}

/-- A shortcut for the instance search. -/
instance interShortcutGroup : NormedAddCommGroup (Inter θ) := (interSpace θ).normedAddCommGroup

/-- A shortcut for the instance search. -/
instance interShortcutSpace : NormedSpace ℂ (Inter θ) := (interSpace θ).normedSpace

/-- The element of `E₀` with the pair of an element of the intersection. -/
def interToEnergy : Inter θ →L[ℂ] Energy :=
  (WithLp.fstL 1 ℂ Energy (Graph θ)).comp (interSpace θ).subtypeL

/-- The element of `E_*` with the pair of an element of the intersection. -/
def interToGraph : Inter θ →L[ℂ] Graph θ :=
  (WithLp.sndL 1 ℂ Energy (Graph θ)).comp (interSpace θ).subtypeL

theorem inter_norm_eq (u : Inter θ) : ‖u‖ = ‖interToEnergy u‖ + ‖interToGraph u‖ := inter_norm u

theorem graph_velocity_value (u : Graph θ) :
    (valueL (Graph.velocity u) : Space → ℂ) = (Graph.velocity u).value := by rw [valueL_apply]

/-- Two paths with the same pairs form a path in the intersection. -/
theorem inter_path {a b : ℝ} (y : C(Icc a b, Energy)) (v : C(Icc a b, Graph θ))
    (h : ∀ t, (y t).fst = Graph.position (v t) ∧
      ((y t).snd : Space → ℂ) =ᵐ[volume] (Graph.velocity (v t)).value) :
    ∃ u : C(Icc a b, Inter θ), ∀ t, interToEnergy (u t) = y t ∧ interToGraph (u t) = v t := by
  have hm (t : Icc a b) : WithLp.toLp 1 (y t,v t) ∈ interSpace θ :=
    ⟨(h t).1,(h t).2.trans (.of_eq (graph_velocity_value (v t)).symm)⟩
  have hc : Continuous fun t => WithLp.toLp 1 (y t,v t) :=
    (WithLp.prod_continuous_toLp 1 Energy (Graph θ)).comp (y.continuous.prodMk v.continuous)
  exact ⟨⟨fun t => ⟨_,hm t⟩,hc.subtype_mk hm⟩,fun t => ⟨rfl,rfl⟩⟩

end Components

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)

/-- The waves in the intersection with zero source. -/
def CommonChart.interWaves : Submodule ℂ C(Icc W.a W.b, Inter (chartWeight η)) :=
  pathComap interToEnergy hc.energyWaves ⊓ pathComap interToGraph hc.graphWaves

/-- A wave in the intersection with zero source is determined by its value at any time. -/
theorem CommonChart.inter_determined :
    Determined hc.interWaves (max (energyFactor Λ K) (graphFactor D W Λ K)) := by
  refine hc.energy_determined.pair hc.graph_determined interToEnergy interToGraph inter_norm_eq ?_
  intro y hy v hv s z hs hs'
  have hv' : WaveEquation hc.cut.normal (graphPosition W.lt.le v) (graphVelocity W.lt.le v)
      fun t => (0 : SumForcing W.a W.b) t :=
    ⟨hv.time,hv.box.trans (zero_sources.2.trans zero_sources.1.symm)⟩
  refine inter_path y v (energy_graph_unique (N := hc.cut.normal) (s := s) hy hv' ?_ ?_)
  · rw [hs,hs']
    exact .of_eq (congrArg (fun f => (f.value : Space → ℂ)) z.2.1)
  · rw [hs,hs']
    exact z.2.2.trans (.of_eq (graph_velocity_value _))

/-- The operator `U(t,s)` on `E₀`. -/
def CommonChart.energyEvolution (t s : W.J) : Energy ≃L[ℂ] Energy :=
  hc.energy_determined.evolution t s

/-- The operator `U(t,s)` on `E_*`. -/
def CommonChart.graphEvolution (t s : W.J) :
    Graph (chartWeight η) ≃L[ℂ] Graph (chartWeight η) := hc.graph_determined.evolution t s

/-- The operator `U(t,s)` on `E₀ ∩ E_*`. -/
def CommonChart.interEvolution (t s : W.J) :
    Inter (chartWeight η) ≃L[ℂ] Inter (chartWeight η) := hc.inter_determined.evolution t s

/-- A path in `E₀` is the wave with zero source and the value z at s exactly if it is
`U(·,s)z`. -/
theorem CommonChart.energyEvolution_iff (s : W.J) (z : Energy) (y : C(Icc W.a W.b, Energy)) :
    (y s = z ∧ WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
      fun t => (0 : SumForcing W.a W.b) t) ↔ ∀ t : W.J, y t = hc.energyEvolution t s z :=
  and_comm.trans (hc.energy_determined.mem_iff s z y)

/-- A path in `E_*` is the wave with zero source and the value z at s exactly if it is
`U(·,s)z`. -/
theorem CommonChart.graphEvolution_iff (s : W.J) (z : Graph (chartWeight η))
    (y : C(Icc W.a W.b, Graph (chartWeight η))) :
    (y s = z ∧ WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
      fun t => ((0 : HomForcing W.a W.b) t).value) ↔ ∀ t : W.J, y t = hc.graphEvolution t s z :=
  and_comm.trans (hc.graph_determined.mem_iff s z y)

/-- The components of the evolution on the intersection are the evolutions of the components. -/
theorem CommonChart.interEvolution_components (t s : W.J) (z : Inter (chartWeight η)) :
    (hc.interEvolution t s z).1.fst = hc.energyEvolution t s z.1.fst ∧
      (hc.interEvolution t s z).1.snd = hc.graphEvolution t s z.1.snd :=
  ⟨hc.inter_determined.map_evolution t s z hc.energy_determined interToEnergy inf_le_left,
    hc.inter_determined.map_evolution t s z hc.graph_determined interToGraph inf_le_right⟩

/-- `st:restart:completed-wave:evolution` (3). The operators `U(t,s)` on `E₀`, on `E_*` and on the
intersection with the sum norm are bounded isomorphisms with the composition law and the inverse
`U(s,t)`, and `(t,s) ↦ U(t,s)z` is continuous. They map the pair of a wave with zero source at the
time s to its pair at the time t. -/
theorem CommonChart.evolution_operators :
    (IsEvolution hc.energyEvolution (energyFactor Λ K) ∧
      IsEvolution hc.graphEvolution (graphFactor D W Λ K) ∧
      IsEvolution hc.interEvolution (max (energyFactor Λ K) (graphFactor D W Λ K))) ∧
    (∀ (s : W.J) (z : Energy) (y : C(Icc W.a W.b, Energy)),
      (y s = z ∧ WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
        fun t => (0 : SumForcing W.a W.b) t) ↔ ∀ t : W.J, y t = hc.energyEvolution t s z) ∧
    (∀ (s : W.J) (z : Graph (chartWeight η)) (y : C(Icc W.a W.b, Graph (chartWeight η))),
      (y s = z ∧ WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
        fun t => ((0 : HomForcing W.a W.b) t).value) ↔
          ∀ t : W.J, y t = hc.graphEvolution t s z) ∧
    ∀ (t s : W.J) (z : Inter (chartWeight η)),
      (hc.interEvolution t s z).1.fst = hc.energyEvolution t s z.1.fst ∧
        (hc.interEvolution t s z).1.snd = hc.graphEvolution t s z.1.snd :=
  ⟨⟨hc.energy_determined.isEvolution,hc.graph_determined.isEvolution,
    hc.inter_determined.isEvolution⟩,hc.energyEvolution_iff,hc.graphEvolution_iff,
    hc.interEvolution_components⟩

end Curvature.ProductSlab
