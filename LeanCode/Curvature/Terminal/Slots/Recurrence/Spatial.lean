import Curvature.Terminal.Slots.Recurrence.Correction
import Curvature.Terminal.Slots.Derivative.Leibniz

/-!
# Realization of the spatial recurrence

For `init:slots` equality on every frame over every point of the
hypersurface gives a tensor field identity. Differentiate this
identity using the ordered Leibniz rule and compare it with the
geometric derivative of the restriction.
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


theorem leading_spatial (q : ℕ) (τ : Finset (Fin (4+q))) (i : Spatial)
    (I : Fin (4+q-τ.card) → Spatial) :
    letI := tangent_finite J (j p)
    let V := arguments τ (T p) (mfderiv S J j p).toLinearMap (b.val ∘ I)
    (h.observation hv b).jet (i.succ :: List.ofFn (slotEmbedding τ I)) =
      covariantEquiv _ _ (h.W (q+1) p) (Fin.cons (mfderiv S J j p (b.val i)) V) := by
  letI := tangent_finite J (j p)
  dsimp only
  rw [← Commute.cons_word]
  erw [h.read_jet hv b (q+1),Fin.comp_cons,h.adapted_succ]
  rw [h.assigned b]

theorem old_slots (q : ℕ) (τ : Finset (Fin (4+q))) (i : Spatial)
    (I : Fin (4+q-τ.card) → Spatial) :
    letI := tangent_finite J (j p)
    let V := arguments τ (T p) (mfderiv S J j p).toLinearMap (b.val ∘ I)
    (h.observation hv b).extra i (List.ofFn (slotEmbedding τ I)) =
      ∑ l, covariantEquiv _ _ (h.W q p) (Function.update V l
        (DivCurl.MaximalVacuum.correction τ (T p) (mfderiv S J j p).toLinearMap
          (h.k p (b.val i)) (h.kSharp p (b.val i)) (b.val ∘ I) l)) := by
  letI := tangent_finite J (j p)
  dsimp only [State.extra]
  have hw : (List.ofFn (slotEmbedding τ I)).length = 4+q := List.length_ofFn
  refine Fintype.sum_equiv (finCongr hw) _ _ (fun l => ?_)
  exact h.correction_at hv b q τ I i (Fin.cast hw l)

theorem spatial_rule : SpatialRule (h.observations hv) := by
  rintro q τ e he _ ⟨p,b,rfl⟩ i I
  letI := tangent_finite S p
  letI := tangent_finite J (j p)
  have H := h.U_deriv_apply b₀ q τ p (b.val i) (b.val ∘ I)
  have hd := Syntax.derivative_value h.spatial (h.k_smooth b₀) b e i I
  rw [h.values_eq hv q τ e he,components_eq_evaluate,← covariant_apply,Fin.comp_cons] at hd
  dsimp only
  rw [h.leading_spatial hv b,h.old_slots hv b]
  exact sub_eq_iff_eq_add.mp (H.symm.trans hd)

include hv in
theorem slots_correct (q : ℕ) (τ : Finset (Fin (4+q))) :
    (slots q τ).value h.spatial (h.k_smooth b₀).coarea = h.U q τ := by
  refine h.values_eq hv q τ _ (fun z hz I => ?_)
  exact slots_read q τ ⟨z,h.observations hv,h.spatial_rule hv,hz⟩ I

end Plaque
end Curvature.Terminal.Slots
