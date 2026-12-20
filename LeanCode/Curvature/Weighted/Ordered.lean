import Curvature.Weighted.Spaces
import Curvature.Sobolev.Directional

/-!
# Ordered derivative arrays

Definition 5.8 uses all coordinate strings for `Dᵃ`, whereas an integer
Sobolev norm counts each multi-index only once. Commutation on smooth
tests identifies a string with its multiplicity index as a weak derivative.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted

abbrev StringIndex (a : ℕ) := Fin a → Fin 3

def multiplicity {a : ℕ} (σ : StringIndex a) : Index :=
  fun i => (List.ofFn σ).count i

def directions {a : ℕ} (σ : StringIndex a) : List X :=
  (List.ofFn σ).map fun i => EuclideanSpace.single i 1

variable {a s : ℕ}

theorem directions_perm (σ : StringIndex a) :
    (directions σ).Perm (Sobolev.coordinateDirections (multiplicity σ)) := by
  let v : Fin 3 → X := fun i => EuclideanSpace.single i 1
  have hp : (List.ofFn σ).Perm ((List.finRange 3).flatMap
      (fun i => List.replicate (multiplicity σ i) i)) := by
    refine List.perm_iff_count.mpr fun i => ?_
    rw [List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _)]
    simp [multiplicity, List.count_replicate]
  simpa only [directions, Sobolev.coordinateDirections, v, List.map_flatMap, List.map_replicate]
    using hp.map v

theorem degree_multiplicity (σ : StringIndex a) : degree (multiplicity σ) = a := by
  have he := (directions_perm σ).length_eq
  simpa [directions, degree] using he.symm

theorem test_commutes {Ω : Region} (σ : StringIndex a) (φ : 𝓓(Ω, ℝ)) :
    Sobolev.testD (directions σ) φ =
      Sobolev.testD (Sobolev.coordinateDirections (multiplicity σ)) φ := by
  have hc : ContDiffOn ℝ a (⇑φ) univ :=
    (φ.contDiff.of_le (by exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤))).contDiffOn
  have he := Sobolev.directional_perm isOpen_univ hc (by simp [directions]) (directions_perm σ)
  apply TestFunction.ext
  intro x
  simpa only [Sobolev.directional_testD] using he (mem_univ x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Region} {f : X → E}

/-- Array indexed by ordered strings, with the Hilbert sum of the entry norms. -/
def ordered (Ω : Region) (a : ℕ) (f : X → E) (x : X) : PiLp 2 (fun _ : StringIndex a => E) :=
  WithLp.toLp 2 (fun σ => derivative Ω (multiplicity σ) f x)

theorem ordered_norm_sq (Ω : Region) (a : ℕ) (f : X → E) (x : X) :
    ‖ordered Ω a f x‖ ^ 2 = ∑ σ : StringIndex a, ‖derivative Ω (multiplicity σ) f x‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

@[simp] theorem ordered_zero (σ : StringIndex 0) (Ω : Region) (f : X → E) (x : X) :
    ordered Ω 0 f x σ = f x := by
  change derivative Ω (multiplicity σ) f x = _
  rw [degree_eq_zero.mp (degree_multiplicity σ), derivative_zero]

theorem ordered_weak (hf : LocalSobolev Ω s f) (ha : a ≤ s) (σ : StringIndex a) :
    Sobolev.HasWeakDeriv volume Ω (directions σ) f (fun x => ordered Ω a f x σ) := by
  have hm : multiplicity σ ∈ Sobolev.indices 3 s := mem_indices.mpr
    ((degree_multiplicity σ).trans_le ha)
  have hw := hf.weak ⟨_, hm⟩
  refine ⟨hf.localL2.locallyIntegrable, Sobolev.HasWeakDeriv.target hw, fun φ => ?_⟩
  rw [test_commutes, (directions_perm σ).length_eq]
  exact Sobolev.HasWeakDeriv.equation hw φ

end Curvature.Weighted
