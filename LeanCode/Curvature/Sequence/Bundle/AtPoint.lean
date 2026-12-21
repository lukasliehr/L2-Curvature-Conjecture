import Curvature.Sequence.Bundle.Tensorial.Linear
import Curvature.Geometry.ConnectionCoordinates
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Realizing the bundle derivative as a multilinear map

For Definition 8.7 a linear family of constant-component fields in
the preferred chart extends the input vectors. The derivative in the
first slot is evaluated directly on a single tangent vector.

See `st:sequence:bundle-setting`.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

open Atlas Function

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
local notation "I" => 𝓘(ℝ,E)
variable {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {D : CovariantDerivative 𝓘(ℝ,E) A V}
variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    {U : Field E V i} (hg : SmoothMetric 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A V)

omit [FiniteDimensional ℝ E] in
theorem Regular.mono {W : Set M} {k : ℕ∞ω} (h : Regular A k O U) (hs : W ⊆ O) :
    Regular A k W U := fun _ h' => h _ (h'.trans hs)

def extend (p : M) : TangentSpace I p →ₗ[ℝ] Vector E M where
  toFun v := constantField (chartAt E p) (mfderiv I I (chartAt E p) p v)
  map_add' u v := by
    funext q
    simp only [constantField,map_add,Pi.add_apply]
    exact map_add (mfderiv I I (chartAt E p) q).inverse _ _
  map_smul' r u := by
    funext q
    simp only [constantField,map_smul,RingHom.id_apply,Pi.smul_apply]
    exact map_smul (mfderiv I I (chartAt E p) q).inverse r _

omit [FiniteDimensional ℝ E] in
theorem extend_at (v : TangentSpace I p) : extend p v p = v := by
  let c := chartAt E p
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have h : (mfderiv I I c p).IsInvertible := ⟨differential hc (mem_chart_source E p),rfl⟩
  exact h.inverse_apply_self v

theorem extend_smooth (v : TangentSpace I p) :
    SmoothOn (extend p v) (chartAt E p).source :=
  constantField_smooth (chart_mem_maximalAtlas p) _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem extend_update (y : Fin i → TangentSpace I p) (j : Fin i) (x : TangentSpace I p) :
    (fun l => extend p (update y j x l)) = update (fun l => extend p (y l)) j (extend p x) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp
  · simp [hk]

variable (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O)

def inSlots (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O) (u : TangentSpace I p) :
    Form (TangentSpace I p) (V p) i := by
  let S := O ∩ (chartAt E p).source
  have hw : IsOpen S := ho.inter (chartAt E p).open_source
  have hx : p ∈ S := ⟨hp,mem_chart_source _ _⟩
  have hs : S ⊆ O := inter_subset_left
  have he (v : TangentSpace I p) : SmoothOn (extend p v) S :=
    (extend_smooth v).mono inter_subset_right
  refine MultilinearMap.mk' (fun y : Fin i → TangentSpace I p =>
    rate hg D U p u (fun j => extend p (y j))) ?_ ?_
  · intro y j v w
    simp only [extend_update,map_add]
    exact rate_add hg D (hU.mono hs) hw hx u (fun l => he (y l)) j (he v) (he w)
  · intro y j r v
    simp only [extend_update,map_smul]
    exact rate_smul hg D (hU.mono hs) hw hx u (fun l => he (y l)) j
      (contMDiffOn_const (c := r)) (he v)

def atPoint (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O) :
    Form (TangentSpace I p) (V p) (i+1) :=
  LinearMap.uncurryLeft (M := fun _ : Fin (i+1) => TangentSpace I p)
    (show TangentSpace I p →ₗ[ℝ] Form (TangentSpace I p) (V p) i from
    { toFun := inSlots hg D hU ho hp
      map_add' u v := by
        ext y
        exact rate_add_left hg D U p u v _
      map_smul' r u := by
        ext y
        exact rate_smul_left hg D U p r u _ })

def derivative (hU : Regular A ∞ O U) (ho : IsOpen O) : Field E V (i+1) := by
  classical
  exact fun q => if hq : q ∈ O then atPoint hg D hU ho hq else 0

include hU ho hp in
theorem derivative_formula (v : Fin (i+1) → TangentSpace I p) :
    derivative hg D hU ho p v = rate hg D U p (v 0) (fun j => extend p (v j.succ)) := by
  rw [derivative,dif_pos hp]
  rfl

end Curvature.Sequence.Bundle
