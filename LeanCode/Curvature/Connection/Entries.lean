import Curvature.Connection.Connection
import Curvature.Connection.Entries.Acceleration

/-!
# Entries of the connection

Lemma 37.3 (`st:connection:entries`). The skew and boost equalities hold
on the entire manifold. On an arbitrary parametrized level the lifted
frame gives the actual Levi-Civita connection and the acceleration is
the gradient of the restricted logarithmic lapse.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The two mixed boost rows and the lowered metric entries. -/
theorem boost_entries (p : M) (i j : Fin 3) :
    C.A i.succ p 0 j.succ = -C.k i j p ∧ C.A i.succ p j.succ 0 = -C.k i j p ∧
    C.A 0 p 0 i.succ = C.a i p ∧ C.A 0 p i.succ 0 = C.a i p ∧
    lower (C.A i.succ p) 0 j.succ = C.k i j p ∧ lower (C.A 0 p) 0 i.succ = -C.a i p ∧
    g p (C.metric.vectorDerivative (C.e j.succ) p (C.e i.succ p)) (C.e 0 p) = C.k i j p ∧
    g p (C.metric.vectorDerivative (C.e i.succ) p (C.e 0 p)) (C.e 0 p) = -C.a i p := by
  obtain ⟨h₁,h₂,h₃⟩ := C.spatial_boost i j p
  obtain ⟨h₄,h₅,h₆⟩ := C.temporal_boost i p
  exact ⟨h₁,h₂,h₄,h₅,h₃,h₆,(C.lower_Aform p _ _ _).symm.trans h₃,
    (C.lower_Aform p _ _ _).symm.trans h₆⟩

theorem rotation_skew (p : M) (X : TangentSpace I p) :
    (rot (C.Aform p X)).transpose = -rot (C.Aform p X) := by
  ext i j
  exact (C.skew_entries p X).2.1 j i

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

theorem rotation_entries (p : N) (u : TangentSpace J p) (i : Fin 3) :
    let X := mfderiv J I j p u
    (C.spatial L).vectorDerivative (C.leafE J j i) p u =
      ∑ l : Fin 3, C.Aform (j p) X l.succ i.succ • C.leafE J j l p ∧
    C.Aform (j p) X 0 i.succ = -C.leafK J j p u (C.leafE J j i p) := by
  refine ⟨C.leafDerivative L p u i, ?_⟩
  rw [C.leafK_apply L, C.push_leafE L]
  exact ((C.boost _ _ i).1.trans (C.boost _ _ i).2.1)

end Setting
end Curvature.Connection
