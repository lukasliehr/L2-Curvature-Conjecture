import Curvature.ProductSlab.Completed.SecondCompare
import Curvature.ProductSlab.Completed.VolumeForcing
import Curvature.ProductSlab.Completed.WaveCones
import Curvature.ProductSlab.Completed.WaveRestrict
import Curvature.ProductSlab.Completed.WaveSecond
import Curvature.ProductSlab.Completed.WaveTraces
import Curvature.ProductSlab.Evolution.Operators
import Curvature.ProductSlab.MasslessEnergy
import Curvature.Restart.Completed.Spaces.Realizations
import Curvature.Strichartz.FixedFace.Chart

/-!
# Wave estimates on every cut of a fixed-face product

Lemma `st:fd152-4:wave-cuts`. Fixed-face data with the constant K give a common chart on every
closed interval of positive length, for the same product, frame, phases and labels and with the
same K, scalar constant and positive weight. Therefore the theorem on compact tests, the two
completed wave theorems and the comparison of the cap spaces hold on this interval with the
constant `C = 100(10⁴K²)`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Optical.NormalizedPhase.Interval
open ProductSlab (CommonChart Data Window chartConstant chartWeight)
open Restart.Completed (LeafMetrics)
open Strichartz.FixedFace (WaveData)

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

/-- Theorem `st:bobo6:massless:energy` on the window of a common chart. -/
theorem compact_energy (𝕜 : Type*) [RCLike 𝕜] (hc : CommonChart D W Λ K ε M η) :
    type_of% (ProductSlab.massless_energy 𝕜 D W hc.cut hc.window_balance hc.sections hc.sobolev
      hc.eps_nonneg hc.one_le_M hc.coefficients ((max_comm _ _).trans_le hc.threshold) hc.small
        hc.multiplier.bound) :=
  ProductSlab.massless_energy 𝕜 D W hc.cut hc.window_balance hc.sections hc.sobolev
    hc.eps_nonneg hc.one_le_M hc.coefficients ((max_comm _ _).trans_le hc.threshold) hc.small
      hc.multiplier.bound

/-- The conclusions of `st:bobo6:massless:energy` and `st:restart:completed-wave:evolution` and the
comparisons of `st:restart:completed-wave:spaces` on the window of a common chart. The type of each
field is the statement of the theorem which it names, for this chart. -/
structure CutWaves (hc : CommonChart D W Λ K ε M η) : Prop where
  /-- The coordinate weight of the graph spaces is the weight of the data. -/
  weight : (chartWeight η : ℝ) = η
  /-- The constant of all estimates. -/
  constant : chartConstant K = 100 * (10 ^ 4 * K ^ 2)
  /-- The estimates for real tests with compact differential support. -/
  real_tests : type_of% (compact_energy ℝ hc)
  /-- The estimates for complex tests with compact differential support. -/
  complex_tests : type_of% (compact_energy ℂ hc)
  /-- The joint representatives and the norms of the forcing classes. -/
  forcing : type_of% hc.forcing_norms
  /-- Item 1, the unique wave in `C(I;E_*)` with a given cap pair at any time. -/
  graph_wave : type_of% hc.graph_wave
  /-- Item 1, the bounds of Y and Z, also with `B_F` in place of `J_F`. -/
  graph_bound : type_of% (@CommonChart.graph_wave_bound _ _ _ _ _ _ _ _ hc)
  graph_transport : type_of% (@CommonChart.graph_transport _ _ _ _ _ _ _ _ hc)
  /-- Item 1, the supremum of the weighted graph norm with the constant 3C. -/
  graph_weighted : type_of% (@CommonChart.graph_weighted _ _ _ _ _ _ _ _ hc)
  graph_inhomogeneous : type_of% (@CommonChart.graph_inhomogeneous _ _ _ _ _ _ _ _ hc)
  /-- Item 1, the bound `B_F ≤ √(2|I|)J_F`. -/
  time_bound : type_of% hc.time_le
  /-- Item 1, the two second derivatives on every slice. -/
  second_compare : type_of% (@CommonChart.second_compare _ _ _ _ _ _ _ _ (chartWeight η) hc)
  /-- Item 1, the product `aT²φ`, the preliminary bound and the bound of `T²φ`. -/
  graph_preliminary : type_of% (@CommonChart.graph_preliminary _ _ _ _ _ _ _ _ hc)
  graph_commutator : type_of% (@CommonChart.graph_commutator _ _ _ _ _ _ _ _ hc)
  /-- Item 1, the tangential derivatives of the traces of `e_iφ` on every face. -/
  frame_pairs : type_of% (@CommonChart.frame_pairs _ _ _ _ _ _ _ _ hc)
  frame_finite : type_of% (@CommonChart.frame_finite _ _ _ _ _ _ _ _ hc)
  /-- Item 2, the unique wave in `C(I;E₀)` with a given cap pair at any time. -/
  energy_wave : type_of% hc.energy_wave
  /-- Item 2, the bound of the energy and of the face norms. -/
  energy_bound : type_of% (@CommonChart.energy_wave_bound _ _ _ _ _ _ _ _ hc)
  position_pairs : type_of% (@CommonChart.position_pairs _ _ _ _ _ _ _ _ hc)
  position_finite : type_of% (@CommonChart.position_finite _ _ _ _ _ _ _ _ hc)
  /-- The waves coincide for common data and forcing. -/
  common_wave : type_of% (@CommonChart.common_wave _ _ _ _ _ _ _ _ hc)
  /-- The two descriptions of the face derivatives of a common wave. -/
  trace_formulas : type_of% (@CommonChart.trace_formulas _ _ _ _ _ _ _ _ hc)
  /-- The face derivatives of a wave with a smooth position are the classical ones. -/
  graph_classical : type_of% (@CommonChart.graph_classical _ _ _ _ _ _ _ _ hc)
  energy_classical : type_of% (@ProductSlab.energy_classical _ D W)
  /-- Item 3, the comparison of two waves of either class in a cone. -/
  cones : ∀ {s δ l R c : ℝ} {x₀ : Angular.Space},
    type_of% (@ProductSlab.wave_cone _ _ s δ l R c _ x₀ hc.cut.normal)
  /-- Item 3, the comparison with a local classical solution. -/
  classical_cones : ∀ {s δ l R c : ℝ} {x₀ : Angular.Space},
    type_of% (@ProductSlab.wave_cone_classical _ _ s δ l R c _ x₀ hc.cut.normal)
  /-- Item 3, the evolution operators on `E₀`, `E_*` and their intersection. -/
  evolution : type_of% hc.evolution_operators
  /-- Item 3, the restrictions to closed subintervals of positive length. -/
  energy_restrict : ∀ {V : Window S} (h : Icc V.a V.b ⊆ Icc W.a W.b),
    type_of% (@CommonChart.energy_restrict _ _ _ _ h _ _ _ _ _ hc)
  graph_restrict : ∀ {V : Window S} (h : Icc V.a V.b ⊆ Icc W.a W.b),
    type_of% (@CommonChart.graph_restrict _ _ _ _ h _ _ _ _ _ hc)
  /-- Item 3, the integrals over a singleton time interval are zero. -/
  singleton : type_of% (CommonChart.singleton_integrals (D := D) (W := W))
  /-- The cap spaces are complete and the compact tests are dense. -/
  complete : type_of% (Restart.Completed.spaces_complete (chartWeight η))
  dense : type_of% (Restart.Completed.tests_dense (chartWeight η))
  /-- The elements of `E_*` are the pairs with finite geometric norm on any slice. -/
  geometric_pairs : type_of% (@LeafMetrics.geometric_pairs _ _ _ _ hc.leafMetrics hc.slope)
  /-- The comparison of the geometric and the coordinate norms. -/
  graph_norms : type_of% (@LeafMetrics.graph_norms _ _ _ _ hc.leafMetrics hc.slope)
  energy_norms : type_of% (@LeafMetrics.energy_norms _ _ _ _ hc.leafMetrics hc.slope)
  /-- The geometric Hessian of an element of `E_*` and its continuity along a path. -/
  hessian : type_of% (@LeafMetrics.hessian_represents _ _ _ _ hc.leafMetrics hc.slope)
  hessian_path : type_of% (@LeafMetrics.hessian_continuous _ _ _ _ hc.leafMetrics hc.slope)

/-- The conclusions hold on every common chart with a positive weight. -/
theorem CutWaves.of_chart (hc : CommonChart D W Λ K ε M η) (hη : 0 < η) : CutWaves hc where
  weight := hc.weight_eq.1 hη
  constant := rfl
  real_tests := compact_energy ℝ hc
  complex_tests := compact_energy ℂ hc
  forcing := hc.forcing_norms
  graph_wave := hc.graph_wave
  graph_bound := hc.graph_wave_bound
  graph_transport := hc.graph_transport
  graph_weighted := hc.graph_weighted
  graph_inhomogeneous := hc.graph_inhomogeneous
  time_bound := hc.time_le
  second_compare := hc.second_compare
  graph_preliminary := hc.graph_preliminary
  graph_commutator := hc.graph_commutator
  frame_pairs := hc.frame_pairs
  frame_finite := hc.frame_finite
  energy_wave := hc.energy_wave
  energy_bound := hc.energy_wave_bound
  position_pairs := hc.position_pairs
  position_finite := hc.position_finite
  common_wave := hc.common_wave
  trace_formulas := hc.trace_formulas
  graph_classical := hc.graph_classical
  energy_classical := ProductSlab.energy_classical
  cones := ProductSlab.wave_cone
  classical_cones := ProductSlab.wave_cone_classical
  evolution := hc.evolution_operators
  energy_restrict h := hc.energy_restrict h
  graph_restrict h := hc.graph_restrict h
  singleton := CommonChart.singleton_integrals
  complete := Restart.Completed.spaces_complete _
  dense := Restart.Completed.tests_dense _
  geometric_pairs := hc.leafMetrics.geometric_pairs hc.slope
  graph_norms := hc.leafMetrics.graph_norms hc.slope
  energy_norms := hc.leafMetrics.energy_norms hc.slope
  hessian := hc.leafMetrics.hessian_represents hc.slope
  hessian_path := hc.leafMetrics.hessian_continuous hc.slope

/-- The common chart of fixed-face data on a closed interval of positive length. -/
theorem cut_chart (h : WaveData D Λ K ε M η) (W : Window S) : CommonChart D W Λ K ε M η :=
  (h.chart.restrict W.sub).1

/-- **Lemma** `st:fd152-4:wave-cuts`. Fixed-face data on `[0,S]` give the compact and the completed
wave estimates and the space comparisons on every closed interval of positive length, with the
constant `100(10⁴K²)` and the coordinate weight `η`. The product, its frame, its phases and the
labels of the faces are those of the data. -/
theorem wave_cuts (h : WaveData D Λ K ε M η) (W : Window S) :
    ∃ hc : CommonChart D W Λ K ε M η, CutWaves hc :=
  ⟨cut_chart h W,.of_chart _ h.weight_pos⟩

end Curvature.Strategy.PrefixWaves
