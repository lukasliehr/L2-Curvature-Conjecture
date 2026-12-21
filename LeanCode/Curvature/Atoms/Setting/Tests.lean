import Curvature.Atoms.Setting.Fields

/-!
# Tests with compact differential support

Definition 105.2 (`st:bobo6:setting`), items (T), (Q) and (H0).
Differentiating a test in a frame direction gives another test. Its
support and the supports of both regional densities are controlled
by the original compact set.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

def differentialSupport (I : ModelWithCorners ℝ E H) (f : M → ℝ) :=
  closure {p | mvfderiv I f p ≠ 0}

structure Test (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop where
  smooth : SmoothScalar I f
  compact : IsCompact (differentialSupport I f)

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t) {f : M → ℝ}

theorem full_support (f : M → ℝ) :
    tsupport (full C f) = differentialSupport I f := by
  apply congrArg closure
  ext p
  simp only [Function.mem_support, mem_setOf_eq, ne_eq]
  apply not_congr
  constructor
  · intro h
    apply ContinuousLinearMap.coe_injective
    exact (C.frame p).ext fun i => congrFun h i
  · intro h
    funext i
    rw [full, D, h, zero_apply]
    rfl

theorem smooth_box (hf : SmoothScalar I f) : SmoothScalar I (C.box f) := by
  rw [funext (C.box_apply hf)]
  apply SmoothScalar.sum
  intro i
  exact (SmoothScalar.constant _).mul
    (((hf.directional (C.smooth i)).directional (C.smooth i)).sub
      (hf.directional (C.metric.smooth_vectorDerivative C.atlas (C.smooth i) (C.smooth i))))

theorem smooth_stress (hf : SmoothScalar I f) (i k : Fin 4) :
    SmoothScalar I (fun p => stress (g := g) f p (C.e i p) (C.e k p)) := by
  have hd (j : Fin 4) : SmoothScalar I (fun p => full C f p j) := hf.directional (C.smooth j)
  simp_rw [stress_entry, sq]
  exact ((hd i).mul (hd k)).sub (((SmoothScalar.constant _).mul
    (C.metric.smooth_pair (C.smooth i) (C.smooth k))).mul
      (SmoothScalar.sum _ fun j => (SmoothScalar.constant _).mul ((hd j).mul (hd j))))

theorem smooth_deformation (i k : Fin 4) :
    SmoothScalar I (fun p => deformation C p (C.e i p) (C.e k p)) := by
  have hn := C.metric.smooth_normal C.clock C.timelike
  have hh (j l : Fin 4) := C.metric.smooth_pair
    (C.metric.smooth_vectorDerivative C.atlas (C.smooth j) hn) (C.smooth l)
  exact (hh i k).add (hh k i)

theorem smooth_bulk (hf : SmoothScalar I f) : SmoothScalar I (bulk C f) := by
  apply ((smooth_box C hf).mul (hf.directional (C.smooth 0))).add
  apply (SmoothScalar.constant _).mul
  apply SmoothScalar.sum
  intro i
  apply SmoothScalar.sum
  intro k
  exact ((SmoothScalar.constant _).mul (smooth_stress C hf i k)).mul (smooth_deformation C i k)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem derivative_zero {p : M} (hp : p ∉ differentialSupport I f) :
    mvfderiv I f p = 0 := by
  by_contra hn
  exact hp (subset_closure hn)

theorem frame_derivative_zero {p : M} (hp : p ∉ differentialSupport I f) (i : Fin 4) :
    mvfderiv I (D I (C.e i) f) p = 0 := by
  have he : D I (C.e i) f =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with z hz
    rw [D, derivative_zero hz, zero_apply]
  exact (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))).trans mfderiv_const

theorem test_derivative (hf : Test I f) (i : Fin 4) :
    Test I (D I (C.e i) f) ∧ HasCompactSupport (D I (C.e i) f) := by
  refine ⟨⟨hf.smooth.directional (C.smooth i), hf.compact.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closure)⟩,
    hf.compact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ isClosed_closure)⟩
  · intro p hp
    exact by_contra fun h => hp (frame_derivative_zero C h i)
  · intro p hp
    exact by_contra fun h => hp (by rw [D, derivative_zero h, zero_apply])

theorem box_support (hf : Test I f) :
    tsupport (C.box f) ⊆ differentialSupport I f ∧ HasCompactSupport (C.box f) := by
  have hs : tsupport (C.box f) ⊆ differentialSupport I f := by
    refine closure_minimal ?_ isClosed_closure
    intro p hp
    by_contra hn
    apply hp
    rw [C.box_apply hf.smooth]
    apply Finset.sum_eq_zero
    intro i _
    rw [D, frame_derivative_zero C hn i, derivative_zero hn, zero_apply, zero_apply, sub_zero, mul_zero]
  exact ⟨hs, hf.compact.of_isClosed_subset (isClosed_tsupport _) hs⟩

theorem regional_support (hf : Test I f) :
    HasCompactSupport (fun p => stress (g := g) f p (C.e 0 p) (C.e 0 p)) ∧
    HasCompactSupport (bulk C f) := by
  have hz (p : M) (hp : p ∉ differentialSupport I f) (i k : Fin 4) :
      stress (g := g) f p (C.e i p) (C.e k p) = 0 := by
    rw [stress_entry]
    simp [full, D, derivative_zero hp]
  constructor
  · refine hf.compact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ isClosed_closure)
    exact fun p hp => by_contra fun h => hp (hz p h _ _)
  · refine hf.compact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ isClosed_closure)
    intro p hp
    by_contra hn
    apply hp
    simp [bulk, contraction, hz p hn, Setting.T, D, derivative_zero hn]

end Curvature.Atoms
