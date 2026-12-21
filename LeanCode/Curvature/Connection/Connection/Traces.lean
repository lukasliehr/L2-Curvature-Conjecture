import Curvature.Connection.Setting
import Curvature.Connection.Connection.Regular
import Curvature.Connection.Entries.Rotation

/-!
# The external and spatial divergences of the connection

Definition 37.2 (`st:connection:connection`), items (4) and (5).
The two trace formulas are functions on spacetime. The spatial formula
agrees on every leaf with the divergence of the pulled back one-form.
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

def Aentry (i k : Fin 4) (p : M) : Dual ℝ (TangentSpace I p) :=
  (Matrix.entryLinearMap ℝ ℝ i k).comp (C.Aform p)

def Fentry (i k : Fin 4) (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) where
  toFun X := (Matrix.entryLinearMap ℝ ℝ i k).comp (C.Fform p X)
  map_add' X Y := by ext v; simp
  map_smul' c X := by ext v; simp

theorem Aentry_apply (i k : Fin 4) (p : M) (X : TangentSpace I p) :
    C.Aentry i k p X = C.Aform p X i k := rfl
theorem Fentry_apply (i k : Fin 4) (p : M) (X Y : TangentSpace I p) :
    C.Fentry i k p X Y = C.Fform p X Y i k := rfl

theorem regular_A :
    External.SmoothArray I (finBasis ℝ E)
      (fun ik : Fin 4 × Fin 4 => External.one I (C.Aentry ik.1 ik.2)) :=
  fun ik => External.regular_one C.metric.toSmoothMetric C.e sign C.smooth
    C.decompose _ _ (fun i => C.smooth_A i ik.1 ik.2)

theorem regular_F :
    External.SmoothArray I (finBasis ℝ E)
      (fun ik : Fin 4 × Fin 4 => External.two I (C.Fentry ik.1 ik.2)) ∧
        ∀ i k, External.Alternating I (C.Fentry i k) := by
  refine ⟨fun ik => External.regular_two C.metric.toSmoothMetric C.e sign C.smooth
    C.decompose _ _ (fun i j => C.smooth_F i j ik.1 ik.2),fun i k p v => ?_⟩
  rw [C.Fentry_apply, C.Fform_diag, Matrix.zero_apply]

/-- Spacetime representative computed by the spatial connection matrices. -/
def S (p : M) : Mat :=
  ∑ i : Fin 3, (matrix (D I (C.e i.succ)) (C.A i.succ) p -
    ∑ k : Fin 3, C.r i p k i • C.A k.succ p)

def Pi (p : M) : Mat := (∑ i, C.a i p • C.A i.succ p) + C.S p

def Q (p : M) : Mat := Matrix.of fun i k => C.divOne (C.Aentry i k) p

def Coulomb : Prop := ∀ p, rot (C.S p) = 0

theorem S_entry (p : M) (u v : Fin 4) :
    C.S p u v = ∑ i : Fin 3, (D I (C.e i.succ) (fun q => C.A i.succ q u v) p -
      C.Aform p (C.spatialDerivative p (C.e i.succ p) i) u v) := by
  simp only [S, matrix, Matrix.sum_apply, Matrix.sub_apply, Matrix.of_apply,
    C.spatialDerivative_eq, map_sum, map_smul]
  rfl

theorem coulomb_iff : C.Coulomb ↔ ∀ (p : M) (u v : Fin 3),
    ∑ i : Fin 3, (D I (C.e i.succ) (fun q => C.r i q u v) p -
      C.Aform p (C.spatialDerivative p (C.e i.succ p) i) u.succ v.succ) = 0 := by
  have he (p : M) (u v : Fin 3) : rot (C.S p) u v =
      ∑ i : Fin 3, (D I (C.e i.succ) (fun q => C.r i q u v) p -
        C.Aform p (C.spatialDerivative p (C.e i.succ p) i) u.succ v.succ) :=
    C.S_entry p u.succ v.succ
  constructor
  · intro h p u v
    rw [← he p u v, h p, Matrix.zero_apply]
  · intro h p
    ext u v
    rw [he p u v, h, Matrix.zero_apply]

theorem Q_entry (p : M) (u v : Fin 4) :
    C.Q p u v = ∑ μ, sign μ * (D I (C.e μ) (fun q => C.A μ q u v) p -
      C.Aform p (C.metric.vectorDerivative (C.e μ) p (C.e μ p)) u v) :=
  C.divOne_eq (C.Aentry u v) (fun μ => C.smooth_A μ u v) p

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

theorem S_leaf (p : N) (u v : Fin 4) :
    C.S (j p) u v = C.restrictDiv L (C.Aentry u v) p := by
  rw [C.S_entry, restrictDiv, leafDiv]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) ?_ ?_
  · have he : (fun q => restrictOne J j (C.Aentry u v) q (C.leafE J j i q)) =
        (fun q => C.A i.succ q u v) ∘ j := by
      funext q
      change C.Aentry u v (j q) (mfderiv J I j q (C.leafE J j i q)) = _
      rw [C.push_leafE L]
      rfl
    rw [he]
    have h := mfderiv_comp_apply p ((C.smooth_A i.succ u v).mdifferentiable (j p))
      (L.smooth.mdifferentiable (by simp) p) (C.leafE J j i p)
    rw [C.push_leafE L] at h
    exact h.symm
  · change _ = C.Aentry u v (j p) (mfderiv J I j p _)
    rw [C.push_leafDerivative L, C.push_leafE L]
    rfl

theorem coulomb_leaf (h : C.Coulomb) (p : N) (u v : Fin 3) :
    C.restrictDiv L (C.Aentry u.succ v.succ) p = 0 := by
  rw [← C.S_leaf L]
  exact congrArg (fun A : Rotation => A u v) (h (j p))

end Setting
end Curvature.Connection
