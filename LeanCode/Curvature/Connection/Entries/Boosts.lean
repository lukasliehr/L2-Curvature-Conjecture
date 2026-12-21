import Curvature.Connection.Entries.Algebra

/-!
# Signs of the boost entries

Lemma 37.3 (`st:connection:entries`), parts (b)–(c). Both temporal
row conventions are computed with the unrestricted second form.
Only its restriction to tangent vectors is symmetric.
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

theorem derivative_normal (p : M) (X : TangentSpace I p) :
    g p (C.metric.vectorDerivative (normal I g t) p X) (normal I g t p) = 0 := by
  have h := C.lower_Aform p X 0 0
  rw [lower, Matrix.of_apply, (C.skew_entries p X).1, mul_zero, C.e_zero] at h
  exact h.symm

theorem acceleration_orthogonal (p : M) :
    g p (C.acceleration p) (normal I g t p) = 0 :=
  C.derivative_normal p _

theorem acceleration_tangent (p : M) : mvfderiv I t p (C.acceleration p) = 0 := by
  have h := C.acceleration_orthogonal p
  rw [C.metric.symm, normal, map_smul, smul_apply, smul_eq_mul, C.metric.gradient_pairing] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (lapse_pos (C.timelike p)).ne')

theorem second_normal_right (p : M) (X : TangentSpace I p) :
    C.second p X (normal I g t p) = 0 := by
  rw [second, SmoothMetric.secondForm, C.derivative_normal, neg_zero]

theorem second_normal_left (p : M) (X : TangentSpace I p) :
    C.second p (normal I g t p) X = -g p (C.acceleration p) X := rfl

theorem perpendicular_normal (p : M) (X : TangentSpace I p) :
    C.perpendicular p X (normal I g t p) = 0 ∧ C.perpendicular p (normal I g t p) X = 0 := by
  rw [perpendicular, perpendicular, C.second_normal_right, C.second_normal_left,
    C.acceleration_orthogonal, C.e_zero, normal_unit (C.timelike p)]
  constructor <;> ring

theorem perpendicular_tangent (p : M) (X Y : TangentSpace I p)
    (hX : mvfderiv I t p X = 0) : C.perpendicular p X Y = C.second p X Y := by
  rw [perpendicular, C.e_zero, C.metric.normal_orthogonal hX, zero_mul, sub_zero]

theorem boost (p : M) (X : TangentSpace I p) (i : Fin 3) :
    C.Aform p X 0 i.succ = C.Aform p X i.succ 0 ∧
    C.Aform p X i.succ 0 = -C.second p X (C.e i.succ p) ∧
    lower (C.Aform p X) 0 i.succ = C.second p X (C.e i.succ p) := by
  have h := (C.skew_entries p X).2.2 i
  have h' : C.Aform p X i.succ 0 = -C.second p X (C.e i.succ p) := by
    rw [C.Aform_entry, sign_succ, one_mul, C.e_zero, second, SmoothMetric.secondForm, neg_neg]
  refine ⟨h,h',?_⟩
  rw [lower, Matrix.of_apply, h, h', sign_zero, neg_one_mul, neg_neg]

theorem spatial_boost (i j : Fin 3) (p : M) :
    C.A i.succ p 0 j.succ = -C.k i j p ∧ C.A i.succ p j.succ 0 = -C.k i j p ∧
      lower (C.A i.succ p) 0 j.succ = C.k i j p := by
  obtain ⟨h,h',h''⟩ := C.boost p (C.e i.succ p) j
  exact ⟨h.trans h',h',h''⟩

theorem temporal_boost (i : Fin 3) (p : M) :
    C.A 0 p 0 i.succ = C.a i p ∧ C.A 0 p i.succ 0 = C.a i p ∧
      lower (C.A 0 p) 0 i.succ = -C.a i p := by
  obtain ⟨h,h',h''⟩ := C.boost p (C.e 0 p) i
  have hx : C.second p (C.e 0 p) (C.e i.succ p) = -C.a i p := by
    rw [C.e_zero, C.second_normal_left]
    rfl
  rw [hx, neg_neg] at h'
  exact ⟨h.trans h',h',h''.trans hx⟩

theorem block_boost (p : M) (x : ℝ) (Y : TangentSpace I p) (j : Fin 3) :
    let U := C.Aform p (x • C.e 0 p + Y)
    let z := x * C.a j p - C.second p Y (C.e j.succ p)
    U 0 j.succ = z ∧ U j.succ 0 = z ∧ lower U 0 j.succ = -z ∧ lower U j.succ 0 = z := by
  let U := C.Aform p (x • C.e 0 p + Y)
  let z := x * C.a j p - C.second p Y (C.e j.succ p)
  have he : U j.succ 0 = z := by
    dsimp only [U,z]
    rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      (C.boost p Y j).2.1, ← sub_eq_add_neg]
    exact congrArg (fun r => x * r - C.second p Y (C.e j.succ p)) (C.temporal_boost j p).2.1
  have hr : U 0 j.succ = z := ((C.skew_entries _ _).2.2 j).trans he
  refine ⟨hr,he,?_,?_⟩
  · exact (show sign 0 * U 0 j.succ = -z by rw [hr, sign_zero, neg_one_mul])
  · exact (show sign j.succ * U j.succ 0 = z by rw [he, sign_succ, one_mul])

theorem normal_expansion (p : M) (X : TangentSpace I p) :
    C.metric.vectorDerivative (normal I g t) p X =
      ∑ i : Fin 3, -C.second p X (C.e i.succ p) • C.e i.succ p := by
  rw [← C.e_zero, C.derivative_frame, Fin.sum_univ_succ, (C.skew_entries p X).1,
    zero_smul, zero_add]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· • C.e i.succ p) (C.boost p X i).2.1

theorem acceleration_expansion (p : M) :
    C.acceleration p = ∑ i : Fin 3, C.a i p • C.e i.succ p := by
  rw [acceleration, C.normal_expansion]
  simp only [C.second_normal_left, neg_neg, a]

end Setting
end Curvature.Connection
