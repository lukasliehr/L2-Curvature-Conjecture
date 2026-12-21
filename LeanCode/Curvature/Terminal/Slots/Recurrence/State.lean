import Curvature.Terminal.Slots.Word
import Curvature.Terminal.Slots.OrderZero
import Curvature.Registration.Prefix.Commute.Exchange

/-!
# Actual frame data for the slot formulas

For `init:slots` the differentiated Bianchi and divergence identities
are taken on the whole original vacuum spacetime. The inverse Gram
matrix in the adapted frame has a negative time entry and three
positive spatial entries.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor Tensor.WeightedContractions
open Harmonic (X)
open DivCurl (Frame frame_nonempty)
open DivCurl.MaximalVacuum (slotEmbedding slot_arguments)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis
open Registration.Prefix

namespace Plaque

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold S ∞ M] [IsManifold J ∞ N] {g : BilinearField J N}
    {j : M → N} {T : ∀ p : M, TangentSpace J (j p)} (h : Plaque g j T)
    (hv : h.ambient.toSmoothMetric.Vacuum) {p : M} (b : Frame h.spatial p)

local notation "G" => h.ambient.toSmoothMetric

theorem adapted_inverse : Commute.inverse g (h.adapted b) = WeylArray.lorentz := by
  have he : Cartan.gram g (h.adapted b) = WeylArray.lorentz := by
    ext i l
    rw [WeylArray.lorentz,Matrix.diagonal_apply]
    exact h.lorentz b i l
  rw [Commute.inverse,he]
  apply Matrix.inv_eq_left_inv
  ext i l
  rw [WeylArray.lorentz,Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases hi : i = l
  · subst l
    simp [← sq]
  · simp [hi]

theorem adapted_four :
    Commute.block (Commute.entries G (h.adapted b)) [] =
      Slots.ambient h.spatial b G (T p) (mfderiv S J j p).toLinearMap := by
  funext a c i l
  rw [Commute.block,List.nil_append,Commute.four]
  simp only [h.adapted_apply]
  rfl

def observation : State where
  input := data h.spatial (h.k_smooth b₀).coarea b
  jet := Commute.entries G (h.adapted b)
  initial := by
    rw [h.adapted_four b]
    exact h.equations b (fun u v => by rw [SmoothMetric.ricciValue,hv]; rfl)
  vacuum := by
    rw [← h.adapted_inverse b]
    exact Commute.vacuum h.atlas G isOpen_univ ((G).vacuumOn_univ.mpr hv)
      (mem_univ _) _
  adjacent := fun A a c l hl => by
    rw [← h.adapted_inverse b]
    exact Commute.adjacent h.atlas G isOpen_univ (mem_univ _) _ A a c hl

theorem read_jet (q : ℕ) (I : Fin (4+q) → Slot) :
    letI := tangent_finite J (j p)
    (h.observation hv b).jet (List.ofFn I) =
      covariantEquiv _ _ (h.W q p) (h.adapted b ∘ I) := by
  letI := tangent_finite J (j p)
  change Commute.entries G (h.adapted b) (List.ofFn I) = _
  rw [Commute.entries_ofFn,h.W_apply]
  rfl

theorem read_restriction (q : ℕ) (τ : Finset (Fin (4+q)))
    (I : Fin (4+q-τ.card) → Spatial) :
    components b.val 0 _ (h.U q τ p) (Fin.elim0,I) =
      (h.observation hv b).jet (List.ofFn (slotEmbedding τ I)) := by
  letI := tangent_finite S p
  letI := tangent_finite J (j p)
  rw [U,temporal_components,slot_arguments,h.read_jet]
  refine congrArg (covariantEquiv _ _ (h.W q p)) (funext fun i => ?_)
  exact (h.adapted_apply b _).symm

def observations : Set State := {z | ∃ (p : M) (b : Frame h.spatial p), z = h.observation hv b}

theorem values_eq (q : ℕ) (τ : Finset (Fin (4+q))) (e : Expression (4+q-τ.card) (q+2))
    (he : ∀ z ∈ h.observations hv, ∀ I, value z.input e I = z.jet (List.ofFn (slotEmbedding τ I))) :
    e.value h.spatial (h.k_smooth b₀).coarea = h.U q τ := by
  funext p
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  letI := tangent_finite S p
  apply (components b.val 0 _).injective
  funext ⟨i,I⟩
  rw [Subsingleton.elim i Fin.elim0,Expression.value,
    value_eq b.val _ (h.spatial.flat p) (h.spatial.symm p) (fun u v => b.property u v),
    h.read_restriction hv]
  exact he _ ⟨p,b,rfl⟩ I

end Plaque
end Curvature.Terminal.Slots
