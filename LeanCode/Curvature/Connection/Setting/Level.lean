import Curvature.Connection.Setting.Basic

/-!
# The spatial frame and induced metric

Definition 37.1 (`st:connection:setting`). The basis in the tangent space
of the level is constructed by inverting the differential of the
inclusion on its image. This works for transverse boundary directions too.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

namespace Level

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold J ∞ N] in
include L in
theorem height (p : N) : t (j p) = s := by
  have hp := mem_range_self (f := j) p
  rwa [L.full] at hp

omit [IsManifold J ∞ N] in
include L in
theorem orthogonal (hg : SmoothMetric I g) (ht : SmoothScalar I t)
    (p : N) (v : TangentSpace J p) :
    g (j p) (normal I g t (j p)) (mfderiv J I j p v) = 0 :=
  hg.normal_orthogonal (level_tangent_in_kernel ht
    (L.smooth.mdifferentiable (by simp) p) L.height v)

include L in
theorem tangent (hg : SmoothMetric I g) (ht : SmoothScalar I t)
    (htime : ∀ p, clockSquare I g t p < 0) (hdim : finrank ℝ E = 4) (p : N) :
    LinearMap.range (mfderiv J I j p).toLinearMap =
      LinearMap.ker (mvfderiv I t (j p)).toLinearMap :=
  hg.level_tangent ht (L.smooth.mdifferentiable (by simp) p) (L.injective p)
    (by simp [Harmonic.X, hdim]) L.height (htime _)

include L in
theorem induced (hg : IsLorentzian I g) (ht : SmoothScalar I t)
    (htime : ∀ p, clockSquare I g t p < 0) :
    IsRiemannian J (inducedField J I j g) := by
  have hpos (p : N) (v : TangentSpace J p) (hv : v ≠ 0) :
      0 < inducedField J I j g p v v := by
    obtain ⟨_, hb⟩ := hg.frame (j p)
    exact hg.level_pos hb (htime _) (level_tangent_in_kernel ht
      (L.smooth.mdifferentiable (by simp) p) L.height v)
      ((map_ne_zero_iff _ (L.injective p)).mpr hv)
  refine ⟨smooth_inducedField hg.toSmoothMetric (L.smooth.mdifferentiable (by simp))
    L.extension ?_, hpos⟩
  intro p v w he
  by_contra hvw
  have hp := hpos p (v - w) (sub_ne_zero.mpr hvw)
  rw [map_sub (inducedField J I j g p), he, sub_self, zero_apply] at hp
  exact lt_irrefl _ hp

/-- This projection is also defined on off-level directions. -/
def project (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) (g : BilinearField I M)
    (p : N) (v : TangentSpace I (j p)) : TangentSpace J p :=
  (inducedField J I j g p).inverse ((g (j p) v).comp (mfderiv J I j p))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem project_pair (hg : SmoothMetric J (inducedField J I j g))
    (p : N) (v : TangentSpace I (j p)) (u : TangentSpace J p) :
    inducedField J I j g p (project J j g p v) u = g (j p) v (mfderiv J I j p u) := by
  rw [project, (hg.invertible p).self_apply_inverse]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem project_image (hg : SmoothMetric J (inducedField J I j g))
    (p : N) (v : TangentSpace J p) :
    project J j g p (mfderiv J I j p v) = v := by
  apply hg.nondegenerate p
  ext w
  rw [project_pair hg, inducedField_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem project_tangent (hg : SmoothMetric J (inducedField J I j g))
    (p : N) (v : TangentSpace I (j p))
    (hv : v ∈ LinearMap.range (mfderiv J I j p).toLinearMap) :
    mfderiv J I j p (project J j g p v) = v := by
  obtain ⟨u, rfl⟩ := hv
  exact congrArg (mfderiv J I j p) (project_image hg p u)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem ortho_basis {p : N} (v : Fin 3 → TangentSpace J p)
    (hv : ∀ i k, inducedField J I j g p (v i) (v k) = if i = k then 1 else 0) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace J p), ⇑b = v := by
  letI := tangent_finite J p
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := congrArg (inducedField J I j g p (v i)) hc
    simpa only [map_sum, map_smul, smul_eq_mul, hv, mul_ite, mul_zero,
      mul_one, Fintype.sum_ite_eq, map_zero] using h
  have hd : Fintype.card (Fin 3) = finrank ℝ (TangentSpace J p) := by
    simp [tangent_finrank, Harmonic.X]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi hd,
    coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩

end Level

namespace Setting

include L C in
theorem spatial : IsRiemannian J (inducedField J I j g) :=
  L.induced C.metric C.clock C.timelike

def leafE (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M)
    (i : Fin 3) (p : N) : TangentSpace J p :=
  Level.project J j g p (C.e i.succ (j p))

include L in
theorem push_leafE (i : Fin 3) (p : N) :
    mfderiv J I j p (C.leafE J j i p) = C.e i.succ (j p) := by
  apply Level.project_tangent (C.spatial L).toSmoothMetric
  rw [L.tangent C.metric.toSmoothMetric C.clock C.timelike C.dim]
  exact C.e_clock i (j p)

include L in
theorem leafE_gram (p : N) (i k : Fin 3) :
    inducedField J I j g p (C.leafE J j i p) (C.leafE J j k p) =
      if i = k then 1 else 0 := by
  simp only [inducedField_apply, C.push_leafE L, C.gram, sign_succ,
    Fin.succ_inj]

def leafFrame (p : N) : Basis (Fin 3) ℝ (TangentSpace J p) :=
  (Level.ortho_basis (fun i => C.leafE J j i p) (C.leafE_gram L p)).choose

theorem leafFrame_apply (p : N) (i : Fin 3) : C.leafFrame L p i = C.leafE J j i p :=
  congrFun (Level.ortho_basis (fun k => C.leafE J j k p) (C.leafE_gram L p)).choose_spec i

theorem leafFrame_orthonormal (p : N) :
    Observer.OrthoFrame (inducedField J I j g p).toBilinForm (C.leafFrame L p) := by
  intro i k
  rw [C.leafFrame_apply L, C.leafFrame_apply L]
  exact C.leafE_gram L p i k

def leafK (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) : BilinearField J N :=
  Hypersurface.secondForm J I C.metric.toSmoothMetric j (fun p => normal I g t (j p))

omit [IsManifold J ∞ N] in
include L in
theorem leafK_apply (p : N) (u v : TangentSpace J p) :
    C.leafK J j p u v = C.second (j p) (mfderiv J I j p u) (mfderiv J I j p v) :=
  C.metric.level_secondForm C.clock C.timelike (L.smooth.mdifferentiable (by simp) p) u v

theorem leafK_entry (p : N) (i k : Fin 3) :
    C.leafK J j p (C.leafFrame L p i) (C.leafFrame L p k) = C.k i k (j p) := by
  rw [C.leafFrame_apply L, C.leafFrame_apply L, C.leafK_apply L, C.push_leafE L,
    C.push_leafE L]
  rfl

theorem leafK_trace (p : N) :
    ∑ i, C.leafK J j p (C.leafFrame L p i) (C.leafFrame L p i) = 0 := by
  simp_rw [C.leafK_entry L]
  exact C.trace_zero (j p)

end Setting
end Curvature.Connection
