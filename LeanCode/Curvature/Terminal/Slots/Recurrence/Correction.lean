import Curvature.Terminal.Slots.Recurrence.State
import Curvature.Terminal.Slots.Boundary

/-!
# The old slots of a differentiated restriction

For `init:slots` the derivative of a normal input inserts the shape
operator. The derivative of a tangent input contributes its normal
component. In an orthonormal frame these are the two branches of
`State.correction`, for derivative slots as well as curvature slots.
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


theorem assigned (q : ℕ) (τ : Finset (Fin (4+q))) (I : Fin (4+q-τ.card) → Spatial) :
    arguments τ (T p) (mfderiv S J j p).toLinearMap (b.val ∘ I) =
      h.adapted b ∘ slotEmbedding τ I :=
  (slot_arguments _ _ _ _ _).trans (funext fun _ => (h.adapted_apply b _).symm)

theorem shape_coordinate (i l : Spatial) :
    b.val.repr (h.kSharp p (b.val i)) l =
      Inputs.second (data h.spatial (h.k_smooth b₀).coarea b) i l := by
  rw [← b.property.coord,ContinuousLinearMap.toBilinForm_apply,h.kSharp_lower,data_second]

theorem correction_at (q : ℕ) (τ : Finset (Fin (4+q))) (I : Fin (4+q-τ.card) → Spatial)
    (i : Spatial) (l : Fin (4+q)) :
    letI := tangent_finite J (j p)
    let w := slotEmbedding τ I
    let V := arguments τ (T p) (mfderiv S J j p).toLinearMap (b.val ∘ I)
    (h.observation hv b).correction i (List.ofFn w) l.val =
      covariantEquiv _ _ (h.W q p) (Function.update V l
        (DivCurl.MaximalVacuum.correction τ (T p) (mfderiv S J j p).toLinearMap
          (h.k p (b.val i)) (h.kSharp p (b.val i)) (b.val ∘ I) l)) := by
  letI := tangent_finite J (j p)
  let A := covariantEquiv _ _ (h.W q p)
  let w := slotEmbedding τ I
  let U := h.adapted b ∘ w
  dsimp only
  rw [h.assigned b]
  have hup (r : Slot) : (h.observation hv b).jet ((List.ofFn (slotEmbedding τ I)).set l.val r) =
      A (Function.update U l (h.adapted b r)) := by
    rw [← Commute.update_word,h.read_jet,Function.comp_update]
  have hw : (List.ofFn w).getD l.val 0 = w l := by
    simp [List.getD]
  rw [State.correction,hw]
  cases hl : (slotOrder τ).symm l with
  | inl a =>
    have he : w l = 0 := by simp [w,slotEmbedding,hl]
    rw [he,Fin.cases_zero]
    let L := (A.toLinearMap U l).comp (mfderiv S J j p).toLinearMap
    have H := congrArg L (b.val.sum_repr (h.kSharp p (b.val i)))
    simp only [map_sum,map_smul,smul_eq_mul,h.shape_coordinate b i] at H
    simp only [hup,h.adapted_succ,DivCurl.MaximalVacuum.correction,hl,Sum.elim_inl]
    exact H
  | inr a =>
    have he : w l = (I a).succ := by simp [w,slotEmbedding,hl]
    rw [he,Fin.cases_succ,hup,h.adapted_zero]
    simp only [DivCurl.MaximalVacuum.correction,hl,Sum.elim_inr,Function.comp_apply,
      MultilinearMap.map_update_smul,smul_eq_mul]
    exact congrArg (· * _) (data_second h.spatial (h.k_smooth b₀).coarea b i (I a))

end Plaque
end Curvature.Terminal.Slots
