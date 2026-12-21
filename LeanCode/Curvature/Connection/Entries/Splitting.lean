import Curvature.Connection.Entries.Immersion

/-!
# Splitting the actual level derivative

Lemma 37.3 (`st:connection:entries`), symmetry in (b) and the Gauss
formula in (c). The projected derivative is the Levi-Civita derivative
of the induced metric, with the timelike normal sign.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart
open Harmonic (X)

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

variable {p : N} {f : X → E} {W : Set X} {U : Set X} {V D : Set E}
    {h : X → Form X} {G : E → Form E} {Z : E → E}

include L in
private theorem transverse_entry
    (R : ChartRepresentative J I j p (j p) p f W)
    (A : MetricRepresentative J (inducedField J I j g) p p h U)
    (B : MetricRepresentative I g (j p) (j p) G V)
    (F : VectorRepresentative I (normal I g t) (j p) (j p) Z D)
    (u v : TangentSpace J p) :
    G (f (extChartAt J p p)) (Immersion.defect f h G (extChartAt J p p)
      (chartD J p p u) (chartD J p p v)) (Z (f (extChartAt J p p))) =
        C.leafK J j p u v := by
  obtain ⟨_,P⟩ := L.immersion_at C R A B F
  have hj := L.smooth.mdifferentiable (by simp) p
  rw [P.transverse, R.agrees p A.source R.mem, R.deriv A.source R.mem hj,
    R.deriv A.source R.mem hj,
    ← C.metric.vectorDerivative_eval C.atlas (C.metric.smooth_normal C.clock C.timelike) B F,
    B.eval B.source B.mem, C.leafK_apply L]
  rfl

include L in
theorem leafK_symm (p : N) (u v : TangentSpace J p) :
    C.leafK J j p u v = C.leafK J j p v u := by
  obtain ⟨_,A⟩ := (C.spatial L).representative_spec p
  obtain ⟨_,B⟩ := C.metric.representative_spec (j p)
  obtain ⟨_,_,R⟩ := L.extension p p (j p) A.source B.source
  obtain ⟨_,_,F⟩ := C.metric.smooth_normal C.clock C.timelike (j p) (j p) B.source
  obtain ⟨_,P⟩ := L.immersion_at C R A B F
  rw [← C.transverse_entry L R A B F, ← C.transverse_entry L R A B F v, P.symm]

theorem k_symm (i k : Fin 3) (p : M) : C.k i k p = C.k k i p := by
  obtain ⟨K, hK, J, hJ, hM, L⟩ := C.levels (t p) (mem_range_self p)
  let q : Fibre t (t p) := ⟨p,rfl⟩
  have h := C.leafK_symm L q (C.leafFrame L q i) (C.leafFrame L q k)
  rw [C.leafK_entry L, C.leafK_entry L] at h
  exact h

include C L in
theorem normal_part (p : N) (v : TangentSpace I (j p))
    (hv : ∀ u, g (j p) v (mfderiv J I j p u) = 0) :
    v = -g (j p) v (normal I g t (j p)) • normal I g t (j p) := by
  have he (i : Fin 3) : g (j p) v (C.e i.succ (j p)) = 0 := by
    rw [← C.push_leafE L i p]
    exact hv _
  conv_lhs => rw [C.decompose (j p) v, Fin.sum_univ_succ]
  simp only [he, mul_zero, zero_smul, Finset.sum_const_zero, add_zero, sign_zero, neg_one_mul,
    C.e_zero]

theorem split_tangent {Y : ∀ q : N, TangentSpace J q} (hY : SmoothField J Y)
    (p : N) (u : TangentSpace J p) :
    Level.tangentDerivative J C.metric.toSmoothMetric j Y p u =
      mfderiv J I j p ((C.spatial L).vectorDerivative Y p u) -
        C.leafK J j p u (Y p) • normal I g t (j p) := by
  obtain ⟨_,A⟩ := (C.spatial L).representative_spec p
  obtain ⟨_,B⟩ := C.metric.representative_spec (j p)
  obtain ⟨_,_,R⟩ := L.extension p p (j p) A.source B.source
  obtain ⟨_,_,F⟩ := C.metric.smooth_normal C.clock C.timelike (j p) (j p) B.source
  obtain ⟨_,_,H⟩ := hY p p A.source
  obtain ⟨_,P⟩ := L.immersion_at C R A B F
  let v := Level.tangentDerivative J C.metric.toSmoothMetric j Y p u -
    mfderiv J I j p ((C.spatial L).vectorDerivative Y p u)
  have he := L.defect_coords C.metric.toSmoothMetric (C.spatial L).toSmoothMetric R H u
  have ht (w : TangentSpace J p) : g (j p) v (mfderiv J I j p w) = 0 := by
    have e := P.tangent (chartD J p p u) (chartD J p p (Y p)) (chartD J p p w)
    rw [R.agrees _ A.source R.mem, ← he, R.deriv A.source R.mem
      (L.smooth.mdifferentiable (by simp) p), B.eval B.source B.mem] at e
    exact e
  have hn : g (j p) v (normal I g t (j p)) = C.leafK J j p u (Y p) := by
    have e := C.transverse_entry L R A B F u (Y p)
    rw [R.agrees _ A.source R.mem, ← he, F.eval B.source F.mem, B.eval B.source B.mem] at e
    exact e
  have hv := C.normal_part L p v ht
  rw [hn, neg_smul] at hv
  exact (sub_eq_iff_eq_add.mp hv).trans (by abel)

end Setting
end Curvature.Connection
