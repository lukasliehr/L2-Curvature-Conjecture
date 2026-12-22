import Curvature.Connection.Equations.Evaluate

/-!
# First-order identities for the connection

Lemmas `st:connection:wave-splitting`, `st:connection:TA-lemma`,
`st:connection:TdivM` and `st:connection:M-lemma` on the whole spacetime of a
setting. Each is the value of an identity in its frame algebra. The spatial
operators agree with the intrinsic ones on every leaf by `lap_leaf`,
`divSpace_leaf` and `divM_leaf`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The scalar wave operator splits into its normal and spatial parts. -/
theorem wave_splitting {f : M → ℝ} (hf : SmoothScalar I f) (p : M) :
    C.box f p = -C.T (C.T f) p + C.lap f p + C.dotA f p := by
  have h := congrArg (ev I p) (C.algebra.box_split ⟨f, hf⟩)
  simp only [frame_ev] at h
  exact h

/-- The splitting for functions with values in a finite array. -/
theorem wave_splitting_array {ι : Type*} {u : M → ι → ℝ}
    (hu : ∀ i, SmoothScalar I fun q => u q i) (p : M) :
    entries C.box u p = -entries C.T (entries C.T u) p + entries C.lap u p +
      entries C.dotA u p :=
  funext fun i => C.wave_splitting (hu i) p

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j) in
/-- The same splitting with the intrinsic Laplacian of a leaf. -/
theorem wave_splitting_leaf {f : M → ℝ} (hf : SmoothScalar I f) (p : N) :
    C.box f (j p) = -C.T (C.T f) (j p) + C.restrictedLaplacian L f p + C.dotA f (j p) := by
  rw [C.wave_splitting hf, C.lap_leaf L hf]

/-- The normal derivative of the spatial connection matrices. -/
theorem TA (i : Fin 3) (p : M) :
    matrix C.T (C.A i.succ) p = matrix (D I (C.e i.succ)) (C.A 0) p + C.F 0 i.succ p +
      C.a i p • C.A 0 p + ∑ l, C.R i l p • C.A l.succ p - comm (C.A 0 p) (C.A i.succ p) := by
  have h := congrArg (evm I p) (C.algebra.TA i)
  simp only [frame_ev] at h
  exact h

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j) in
/-- The divergence of an arbitrary triple of leaf functions. -/
theorem divTriple_frame (V : Fin 3 → N → ℝ) (p : N) :
    C.divTriple L V p = ∑ i, D J (C.leafE J j i) (V i) p - ∑ l, C.beta l (j p) * V l p := by
  rw [divTriple, C.leafDiv_frame L]
  simp only [C.triple_apply L]

/-- The normal derivative of the divergence of a real triple. -/
theorem T_divSpace {V : Fin 3 → M → ℝ} (hV : ∀ i, SmoothScalar I (V i)) (p : M) :
    C.T (C.divSpace V) p = C.divSpace (fun i => C.T (V i)) p + ∑ i, C.a i p * C.T (V i) p +
      ∑ i, ∑ l, C.R i l p * C.d (V i) p l - ∑ l, C.T (C.beta l) p * V l p := by
  have h := congrArg (ev I p) (C.algebra.T_div fun i => ⟨V i, hV i⟩)
  simp only [frame_ev] at h
  have hb (l : Fin 3) : (C.algebra.β l).1 = C.beta l := funext fun q => C.ev_β q l
  have hd : (C.algebra.div fun i => ⟨V i, hV i⟩).1 = C.divSpace V := funext fun q => C.ev_div q _
  rw [hd] at h
  simp only [hb] at h
  exact h

/-- The normal derivative of the divergence of the contracted connection. -/
theorem T_divM (p : M) :
    matrix C.T (C.divMat C.Mentry) p = C.divMat (fun i => matrix C.T (C.Mentry i)) p +
      ∑ i, C.a i p • matrix C.T (C.Mentry i) p +
      ∑ i, ∑ l, C.R i l p • matrix (D I (C.e l.succ)) (C.Mentry i) p -
      ∑ l, C.T (C.beta l) p • C.Mentry l p := by
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact C.T_divSpace (fun i => C.smooth_Mentry i u v) p

/-- Zero momentum on every leaf identifies the contraction of the second
form with the derivative of the connection. -/
theorem M_identity (hm : C.Momentum) (p : M) :
    ∑ i, ∑ l, C.k i l p • matrix (D I (C.e i.succ)) (C.A l.succ) p =
      C.divMat C.Mentry p - ∑ i, ∑ m, ∑ l, (C.k i m p * C.r i p m l) • C.A l.succ p := by
  have h := congrArg (evm I p) (C.algebra.M_identity (C.algebra_momentum hm))
  simp only [frame_ev] at h
  exact h

end Curvature.Connection.Setting
