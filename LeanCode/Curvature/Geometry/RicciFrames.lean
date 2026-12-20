import Curvature.Geometry.Bianchi

/-!
# Ricci in frames and charts

Part 2, `st:geometry:ricci-frames`. Coordinate contractions are derived from
the trace, with arbitrary finite index type and both signs allowed. The empty
basis is permitted.
-/

open Module Set
open scoped Matrix Manifold

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : E → Form E} {U : Set E} {x : E}

def gram (B : Form E) (b : Basis ι ℝ E) : Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrix b B.toBilinForm

omit [FiniteDimensional ℝ E] in
theorem gram_apply (B : Form E) (b : Basis ι ℝ E) (i j : ι) :
    gram B b i j = B (b i) (b j) := by
  rw [gram, LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply]

theorem gram_det_ne_zero {B : Form E} (hB : B.IsInvertible) (b : Basis ι ℝ E) :
    (gram B b).det ≠ 0 := by
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B := B.toBilinForm) b).mp
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro u hu
  apply hB.injective
  ext v
  rw [map_zero, zero_apply]
  exact hu v

theorem traceL_eq_sum (A : Lin E E) (b : Basis ι ℝ E) :
    traceL (E := E) A = ∑ i, b.repr (A (b i)) i := by
  rw [traceL_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]

namespace IsMetricOn

omit [FiniteDimensional ℝ E] in
theorem inverse_gram_symm (hg : IsMetricOn g U) (hx : x ∈ U) (b : Basis ι ℝ E) (i j : ι) :
    (gram (g x) b)⁻¹ i j = (gram (g x) b)⁻¹ j i := by
  have he : (gram (g x) b)ᵀ = gram (g x) b := by
    ext a c
    rw [Matrix.transpose_apply, gram_apply, gram_apply, hg.symm x hx]
  have hi : ((gram (g x) b)⁻¹)ᵀ = (gram (g x) b)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, he]
  exact congrArg (fun A : Matrix ι ι ℝ => A j i) hi

theorem coord_inverse_gram (hg : IsMetricOn g U) (hx : x ∈ U)
    (b : Basis ι ℝ E) (v : E) (i : ι) :
    b.repr v i = ∑ k, (gram (g x) b)⁻¹ i k * g x v (b k) := by
  let G := gram (g x) b
  have hd : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_det_ne_zero (hg.invertible x hx) b))
  have he (k : ι) : g x v (b k) = ∑ j, G k j * b.repr v j := by
    rw [hg.symm x hx]
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, G, gram_apply, mul_comm]
  change _ = ∑ k, G⁻¹ i k * g x v (b k)
  simp_rw [he, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, hd]
  simp [Matrix.one_apply]

/-- Ricci is the contraction on the first and third slots. -/
theorem ricci_eq_sum (hg : IsMetricOn g U) (hx : x ∈ U)
    (b : Basis ι ℝ E) (v w : E) :
    ricci g x v w = ∑ i, ∑ k, (gram (g x) b)⁻¹ i k *
      curvatureValue g x (b i) v (b k) w := by
  change traceL (E := E) (ricciEnd g x v w) = _
  rw [traceL_eq_sum _ b]
  exact Finset.sum_congr rfl fun i _ => hg.coord_inverse_gram hx b _ i

/-- Scalar curvature is the inverse-metric contraction of the two Ricci slots. -/
theorem scalar_eq_sum (hg : IsMetricOn g U) (hx : x ∈ U) (b : Basis ι ℝ E) :
    scalarCurvature g x = ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * ricci g x (b i) (b j) := by
  rw [scalarCurvature, traceL_eq_sum _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [hg.coord_inverse_gram hx b, ContinuousLinearMap.comp_apply,
    (hg.invertible x hx).self_apply_inverse]

omit [DecidableEq ι] [Fintype ι] in
theorem ricci_symm (hg : IsMetricOn g U) (hx : x ∈ U) (v w : E) :
    ricci g x v w = ricci g x w v := by
  letI := FiniteDimensional.complete ℝ E
  let b := finBasis ℝ E
  rw [hg.ricci_eq_sum hx b, hg.ricci_eq_sum hx b w v, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl fun i _ => ?_)
  rw [hg.inverse_gram_symm hx b i k, hg.pair_symmetry hx]

variable {b : Basis ι ℝ E} {ε : ι → ℝ}

omit [FiniteDimensional ℝ E] in
theorem signed_inverse {B : Form E}
    (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, B (b i) (b j) = if i = j then ε i else 0) :
    (gram B b)⁻¹ = Matrix.diagonal ε := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_diagonal, gram_apply, hb, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [hε]
  · simp [hij]

theorem ricci_signed (hg : IsMetricOn g U) (hx : x ∈ U)
    (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (v w : E) :
    ricci g x v w = ∑ i, ε i * curvatureValue g x (b i) v (b i) w := by
  rw [hg.ricci_eq_sum hx b, signed_inverse hε hb]
  simp [Matrix.diagonal_apply, ite_mul]

theorem scalar_signed (hg : IsMetricOn g U) (hx : x ∈ U)
    (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    scalarCurvature g x = ∑ i, ε i * ricci g x (b i) (b i) := by
  rw [hg.scalar_eq_sum hx b, signed_inverse hε hb]
  simp [Matrix.diagonal_apply, ite_mul]

end IsMetricOn

end Curvature.Chart

namespace Curvature.SmoothMetric

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {p : M}

/-- Ricci evaluated in the order of its two inputs. -/
def ricciValue (p : M) (v w : TangentSpace I p) : ℝ := hg.ricciJet 0 p ![v, w]

theorem ricciValue_eq (v w : TangentSpace I p) :
    hg.ricciValue p v w = ricci (hg.representative p) (extChartAt I p p)
      (chartD I p p v) (chartD I p p w) := rfl

theorem ricciValue_symm (v w : TangentSpace I p) :
    hg.ricciValue p v w = hg.ricciValue p w v := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  rw [ricciValue_eq, ricciValue_eq, hP.metric.ricci_symm hP.mem]

/-- Every compatible chart supplies smooth local coefficients of the Ricci field. -/
theorem ricciValue_on (hatlas : HasChartExtensions I I (id : M → M))
    {a : M} {G : E → Form E} {U : Set E} (hG : MetricRepresentative I g a p G U)
    {z : M} (hz : z ∈ (extChartAt I a).source) (hu : extChartAt I a z ∈ U)
    (u v : TangentSpace I z) :
    hg.ricciValue z u v = ricci G (extChartAt I a z) (chartD I a z u) (chartD I a z v) := by
  rw [ricciValue, hg.ricciJet_eq hatlas (show MetricRepresentative I g a z G U from
    ⟨hz, hu, hG.metric, hG.agrees⟩)]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ (TangentSpace I p)}
    {ε : ι → ℝ}

/-- The signed Ricci and scalar formulas for any orthonormal frame. -/
theorem signed_traces (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, g p (b i) (b j) = if i = j then ε i else 0) :
    (∀ v w, hg.ricciValue p v w = ∑ i, ε i * hg.four p (b i) v (b i) w) ∧
    hg.scalar p = ∑ i, ε i * hg.ricciValue p (b i) (b i) := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  obtain ⟨e, he⟩ := chartD_invertible I hP.source
  have hd (v : TangentSpace I p) : e.toLinearEquiv v = chartD I p p v := DFunLike.congr_fun he v
  let c := b.map e.toLinearEquiv
  have hc (i j : ι) :
      hg.representative p (extChartAt I p p) (c i) (c j) = if i = j then ε i else 0 := by
    unfold c
    rw [Basis.map_apply, Basis.map_apply, hd, hd, hP.eval hP.source hP.mem, hb]
  constructor
  · intro v w
    rw [ricciValue_eq, hP.metric.ricci_signed hP.mem hε hc]
    simp only [c, Basis.map_apply, hd, four_eq]
  · unfold scalar
    rw [hP.metric.scalar_signed hP.mem hε hc]
    simp only [c, Basis.map_apply, hd, ricciValue_eq]

end Curvature.SmoothMetric
