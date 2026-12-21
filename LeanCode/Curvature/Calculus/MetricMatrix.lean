import Curvature.Geometry.MetricDefinitions.Pairing
import Curvature.Measure.SpectralBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Positive metric matrices and continuous squared lengths

Part 20, `st:xb-208:metric-matrix`. The two-form comparison is
expressed in an orthonormal basis for the first form. The length
formula uses every ordered covariant slot, including rank zero.
-/

open Matrix Module Set
open scoped Matrix RealInnerProductSpace
noncomputable section

namespace Curvature.MetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} {a b : ℝ}

theorem spectral (h : H.PosDef)
    (hb : ∀ v : EuclideanSpace ℝ ι, a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ H *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ H *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2) :
    (∀ i, 0 < h.isHermitian.eigenvalues i ∧ h.isHermitian.eigenvalues i ∈ Icc a b) ∧
      H.det = ∏ i, h.isHermitian.eigenvalues i :=
  ⟨fun i => ⟨h.eigenvalues_pos i,(spectral_bounds h.isHermitian a b).mp hb i⟩,
    by simpa using h.isHermitian.det_eq_prod_eigenvalues⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem relative {g h : LinearMap.BilinForm ℝ V} {e : Basis ι ℝ V}
    (he : Observer.OrthoFrame g e) (hs : ∀ u v, h u v = h v u)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (hb : ∀ v, a * g v v ≤ h v v ∧ h v v ≤ b * g v v) :
    let M := LinearMap.BilinForm.toMatrix e h
    ∃ hM : M.PosDef,
      (∀ i, 0 < hM.isHermitian.eigenvalues i ∧ hM.isHermitian.eigenvalues i ∈ Icc a b) ∧
      M.det = ∏ i, hM.isHermitian.eigenvalues i := by
  intro M
  have hM : M.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.isHermitian_iff_isSymm]
      apply Matrix.IsSymm.ext
      intro i j
      exact hs _ _
    · intro v hv
      unfold M
      rw [star_trivial,LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact hp _ ((map_ne_zero_iff _ e.equivFun.symm.injective).mpr hv)
  refine ⟨hM,spectral hM ?_⟩
  have hg : LinearMap.BilinForm.toMatrix e g = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,he,Matrix.one_apply]
  intro v
  have hn : g (e.equivFun.symm v.ofLp) (e.equivFun.symm v.ofLp) = ‖v‖ ^ 2 := by
    rw [← LinearMap.BilinForm.dotProduct_toMatrix_mulVec,hg,one_mulVec,
      ← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  unfold M
  rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec,← hn]
  exact hb _

variable {d : ℕ}

/-- The coordinate contraction against one inverse matrix per slot. -/
def squared (H : Matrix ι ι ℝ) (A : (Fin d → ι) → ℝ) : ℝ :=
  ∑ i, ∑ j, A i * A j * ∏ k, H⁻¹ (i k) (j k)

theorem squared_zero (H : Matrix ι ι ℝ) (A : (Fin 0 → ι) → ℝ) :
    squared H A = A Fin.elim0 ^ 2 := by
  simp only [squared,Fintype.sum_subsingleton _ Fin.elim0,Finset.univ_eq_empty,
    Finset.prod_empty,mul_one,sq]

omit [DecidableEq ι] in
private theorem sum_covariant (F : Tensor.Index ι 0 d → ℝ) :
    ∑ i, F i = ∑ i, F (Fin.elim0,i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]

theorem norm_sq (e : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (hp : ∀ v, v ≠ 0 → 0 < L v v) (A : Tensor V 0 d) :
    Tensor.metricNorm L A ^ 2 = squared (Matrix.of fun i j => L (e i) (e j))
      (fun i => Tensor.components e 0 d A (Fin.elim0,i)) := by
  letI := Module.Finite.of_basis e
  have hn : 0 ≤ Tensor.metricPair L 0 d A A := by
    by_cases h : A = 0
    · rw [h,map_zero]
    · exact ((Tensor.metricPair_riemannian hs hp 0 d).2 A h).le
  rw [Tensor.metricNorm,Real.sq_sqrt hn,Tensor.metricPair_components e L hs]
  simp only [sum_covariant,Finset.univ_eq_empty,Finset.prod_empty,one_mul,squared]

theorem continuousOn_squared :
    ContinuousOn (fun z : Matrix ι ι ℝ × ((Fin d → ι) → ℝ) => squared z.1 z.2)
      {z | z.1.PosDef} := by
  rw [continuousOn_iff_continuous_restrict]
  let U := {z : Matrix ι ι ℝ × ((Fin d → ι) → ℝ) | z.1.PosDef}
  have hi : Continuous (fun z : U => (z.val.1)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun z =>
      (continuousAt_matrix_inv z.val.1 ?_).comp (f := fun z : U => z.val.1)
        continuous_subtype_val.fst.continuousAt
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv] using
      continuousAt_inv₀ (show z.val.1.det ≠ 0 from z.property.det_pos.ne')
  have hc (i) : Continuous (fun z : U => z.val.2 i) :=
    (continuous_apply i).comp continuous_subtype_val.snd
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hc i).mul (hc j)).mul (continuous_finsetProd _ fun k _ => hi.matrix_elem (i k) (j k))

theorem continuousOn_density :
    ContinuousOn (fun z : Matrix ι ι ℝ × Matrix ι ι ℝ => Real.sqrt (z.1.det / z.2.det))
      {z | z.1.PosDef ∧ z.2.PosDef} :=
  (continuous_fst.matrix_det.continuousOn.div continuous_snd.matrix_det.continuousOn
    (fun _ hz => hz.2.det_pos.ne')).sqrt

end Curvature.MetricMatrix
