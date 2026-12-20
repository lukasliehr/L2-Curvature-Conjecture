import Curvature.Optical.Flow.Parameter

/-!
# Maximal flows and their parameters

* Definition 29.11, `st:fd031-1:solution`, uses `Solution`.
* Lemma 29.10, `st:optical-a:local-ode`, is given by `cylinder_maxima`,
  `local_ode`, `Solution.unique_near` and `Solution.unique`.
* Lemma 29.16, `st:optical:maximal-flow`, is assembled below.
* Corollary 29.17, `st:optical:parameter-flow`, is given by
  `parameter_maximal_solution` and `parameter_flow`.
-/

open Set Curvature.Parabolic
open scoped ContDiff

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {V : ℝ × E → E} {k : ℕ∞}

/-- Lemma 29.16. The maximal interval, representative and open domain
are the same in all conclusions. Uniqueness on the interval follows
from `MaximalSolution.unique`. -/
theorem maximal_flow (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k) :
    (∀ s a, (s, a) ∈ U →
      IsOpen (flowTime U V s a) ∧ ContDiffOn ℝ 1 (trajectory U V s a) (flowTime U V s a) ∧
        MaximalSolution U V s a (flowTime U V s a) (trajectory U V s a)) ∧
    IsOpen (flowDomain U V) ∧ ContDiffOn ℝ 1 (flow U V) (flowDomain U V) ∧
    (∀ ℓ : ℕ∞, ContDiffOn ℝ ℓ V U →
      ContDiffOn ℝ (min k (ℓ + 1)) (flow U V) (flowDomain U V)) ∧
    (∀ s, IsOpen (sliceDomain U V s) ∧
      SpatialRegular k (sliceDomain U V s) (sliceFlow U V s) ∧
      SpatialRegular k (sliceDomain U V s) (sliceVelocity U V s) ∧
      ∀ p ∈ sliceDomain U V s, ∀ j : ℕ, (j : ℕ∞) ≤ k →
        HasDerivAt (fun t => spatialJet j (sliceFlow U V s) (t, p.2))
          (spatialJet j (sliceVelocity U V s) p) p.1) ∧
    ∀ t s, IsOpen (stateDomain U V t s) ∧ IsOpen (stateDomain U V s t) ∧
      ContDiffOn ℝ k (stateMap U V t s) (stateDomain U V t s) ∧
      ContDiffOn ℝ k (stateMap U V s t) (stateDomain U V s t) ∧
      MapsTo (stateMap U V t s) (stateDomain U V t s) (stateDomain U V s t) ∧
      MapsTo (stateMap U V s t) (stateDomain U V s t) (stateDomain U V t s) ∧
      InvOn (stateMap U V s t) (stateMap U V t s) (stateDomain U V t s) (stateDomain U V s t) :=
  ⟨fun _ _ => maximal_solution hU hv hk, isOpen_flowDomain hU hv hk, flow_joint_C1 hU hv hk,
    fun _ => contDiffOn_flow hU hv hk,
    fun s => ⟨isOpen_sliceDomain hU hv hk s, spatial_sliceFlow hU hv hk s,
      spatial_sliceVelocity hU hv hk s, fun _ hp => time_jet_sliceFlow hU hv hk s hp⟩,
    state_diffeomorphism hU hv hk⟩

end Curvature.Optical
