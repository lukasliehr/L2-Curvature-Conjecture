import Curvature.DivCurl.Vacuum.Basic
import Curvature.DivCurl.Components.Observer

/-!
# The adapted basis and observer norm of a vacuum hypersurface

Definition 135.6 (`st:weighted-divcurl:vacuum`). We adjoin the specified
future unit normal to the images of the spatial basis. The observer
contraction uses all four ambient slots, including in the case of
covariant derivatives restricted to this hypersurface.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

local notation "I" => 𝓘(ℝ, E)

def frame (b : Frame h.spatial p) : Slot → TangentSpace J (j p) :=
  Fin.cons (T p) (fun i => mfderiv I J j p (b.val i))

@[simp] theorem frame_zero (b : Frame h.spatial p) : h.frame b 0 = T p := rfl

@[simp] theorem frame_succ (b : Frame h.spatial p) (i : Spatial) :
    h.frame b i.succ = mfderiv I J j p (b.val i) := rfl

theorem frame_gram (b : Frame h.spatial p) (a c : Slot) :
    g (j p) (h.frame b a) (h.frame b c) =
      if a = c then (if a = 0 then -1 else 1) else 0 := by
  induction a using Fin.cases <;> induction c using Fin.cases
  · exact h.unit p
  · rename_i i
    simp [h.normal, Ne.symm (Fin.succ_ne_zero i)]
  · rw [h.ambient.symm]
    simp [h.normal]
  · rename_i i k
    simp only [frame_succ, Fin.succ_inj, Fin.succ_ne_zero, if_false]
    exact b.property i k

theorem frame_independent (b : Frame h.spatial p) : LinearIndependent ℝ (h.frame b) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have hi := congrArg (g (j p) (h.frame b i)) hc
  simp only [map_sum, map_smul, smul_eq_mul, frame_gram, mul_ite, mul_zero,
    Fintype.sum_ite_eq, map_zero] at hi
  split_ifs at hi <;> simpa using hi

def adapted (b : Frame h.spatial p) : Basis Slot ℝ (TangentSpace J (j p)) :=
  basisOfLinearIndependentOfCardEqFinrank (h.frame_independent b)
    ((tangent_finrank (p := j p) («I» := J)).trans h.ambient_dim).symm

theorem adapted_apply (b : Frame h.spatial p) (i : Slot) : h.adapted b i = h.frame b i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

@[simp] theorem adapted_zero (b : Frame h.spatial p) : h.adapted b 0 = T p :=
  h.adapted_apply b 0

@[simp] theorem adapted_succ (b : Frame h.spatial p) (i : Spatial) :
    h.adapted b i.succ = mfderiv I J j p (b.val i) := h.adapted_apply b i.succ

theorem lorentz (b : Frame h.spatial p) :
    Observer.LorentzFrame (g (j p)).toBilinForm (h.adapted b) 0 := by
  intro i k
  rw [ContinuousLinearMap.toBilinForm_apply, adapted_apply, adapted_apply]
  exact h.frame_gram b i k

theorem observer_ortho (b : Frame h.spatial p) :
    Observer.OrthoFrame (Observer.form (g (j p)).toBilinForm (T p)) (h.adapted b) := by
  simpa only [adapted_zero] using (h.lorentz b).ortho

def ambientArray (b : Frame h.spatial p) : Components := fun i j' k l =>
  h.ambient.four (j p) (h.adapted b i) (h.adapted b j') (h.adapted b k) (h.adapted b l)

theorem ambientArray_apply (b : Frame h.spatial p) (i a k l : Slot) :
    h.ambientArray b i a k l =
      g (j p) (h.ambient.mixed (j p) (h.frame b i) (h.frame b a) (h.frame b l)) (h.frame b k) := by
  unfold ambientArray
  simp only [adapted_apply, h.ambient.lower_mixed]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem ambient_norm (b : Frame h.spatial p) (c : Basis κ ℝ (TangentSpace J (j p))) :
    h.ambient.observerSq 0 (T p) c = spacetimeNorm (h.ambientArray b) ^ 2 := by
  simpa only [adapted_zero] using!
    observerSq_eq_spacetimeNorm_sq h.ambient.toSmoothMetric (h.lorentz b) c

theorem ambient_slots (b : Frame h.spatial p) {r : ℕ}
    (c : Basis κ ℝ (TangentSpace J (j p)))
    (A : MultilinearMap ℝ (fun _ : Fin r => TangentSpace J (j p)) ℝ) :
    Observer.contract (Observer.form (g (j p)).toBilinForm (T p)) c A A =
      ∑ idx : Fin r → Slot, A (fun i => h.adapted b (idx i)) ^ 2 :=
  (h.observer_ortho b).contract_eq_sq c A

end Curvature.DivCurl.MaximalVacuum
