import Curvature.LinearAlgebra.Diagonal
import Curvature.Optical.ShortNull.Slab.Norms

/-!
# Fibre lengths on a short null slab

Definition `st:short-null:setting` (2). The positive form `g + 2T♭⊗T♭` gives a length on tensors
over every subspace of a tangent space of the spacetime. On the tangent spaces of the leaves and
of the sections it is the induced metric. On those of the null hypersurface it is positive,
although the metric is degenerate there. Tensors use the metric on vector slots and its dual on
covector slots, complexified tensors the Hermitian length and arrays the sum of squares.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)

section Fibre

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ} {ι : Type*} [Fintype ι]

/-- The length of a finite array of complexified tensors `a_i + √-1 b_i`, from the metric on
vector slots and the dual metric on covector slots. -/
def arrayLength (L : V ≃ₗ[ℝ] Dual ℝ V) (F : ι → Tensor V r s × Tensor V r s) : ℝ :=
  √(∑ i, (Tensor.metricPair L r s (F i).1 (F i).1 + Tensor.metricPair L r s (F i).2 (F i).2))

/-- The length of one real tensor. -/
theorem arrayLength_real (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V r s) :
    arrayLength L (fun _ : Unit => (F,0)) = Tensor.metricNorm L F := by
  simp [arrayLength,Tensor.metricNorm]

/-- In an orthonormal basis this is the square sum of all complex components. -/
theorem arrayLength_ortho {κ : Type*} [Fintype κ] [DecidableEq κ] {L : V ≃ₗ[ℝ] Dual ℝ V}
    {b : Basis κ ℝ V} (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (F : ι → Tensor V r s × Tensor V r s) :
    arrayLength L F = ‖(WithLp.toLp 2 fun q : ι × Tensor.Index κ r s =>
      (⟨Tensor.components b r s (F q.1).1 q.2,Tensor.components b r s (F q.1).2 q.2⟩ : ℂ) :
        EuclideanSpace ℂ (ι × Tensor.Index κ r s))‖ := by
  rw [arrayLength,EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Tensor.metricPair_ortho hb,Tensor.metricPair_ortho hb,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_mk]

end Fibre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

namespace Ambient

variable (A : Ambient I g t) (p : M) (W : Submodule ℝ (TangentSpace I p))

include A in
theorem restrict_nondegenerate :
    ((Observer.form (g p).toBilinForm (normal I g t p)).restrict W).Nondegenerate := by
  constructor <;> intro u hu <;> by_contra h
  · exact (A.positive_definite p (fun he => h (Subtype.ext he))).ne' (hu u)
  · exact (A.positive_definite p (fun he => h (Subtype.ext he))).ne' (hu u)

/-- The positive form `g + 2T♭⊗T♭` on a subspace W of the tangent space. -/
def flatOn : W ≃ₗ[ℝ] Dual ℝ W :=
  letI := tangent_finite I p
  ((Observer.form (g p).toBilinForm (normal I g t p)).restrict W).toDual
    (A.restrict_nondegenerate p W)

theorem flatOn_apply (u v : W) : A.flatOn p W u v = Observer.form (g p).toBilinForm
    (normal I g t p) (u : TangentSpace I p) (v : TangentSpace I p) := rfl

theorem flatOn_symm (u v : W) : A.flatOn p W u v = A.flatOn p W v u :=
  Observer.form_symm (g := (g p).toBilinForm) (A.metric.symm p) _ _ _

theorem flatOn_positive {v : W} (hv : v ≠ 0) : 0 < A.flatOn p W v v :=
  A.positive_definite p fun h => hv (Subtype.ext h)

/-- On spatial vectors the positive form is the metric of the leaf. -/
theorem flatOn_spatial (hW : ∀ w ∈ W, mvfderiv I t p w = 0) (u v : W) :
    A.flatOn p W u v = g p u v := by
  have h (w : W) : g p w (normal I g t p) = 0 :=
    (A.metric.symm _ _ _).trans ((A.spatial_iff p _).mpr (hW w w.2))
  rw [flatOn_apply,Observer.form_apply]
  repeat rw [ContinuousLinearMap.toBilinForm_apply]
  rw [h,h,mul_zero,add_zero]

/-- The tangent space of the leaf, the fibre of the spatial slots. -/
def leafSpace (_A : Ambient I g t) (p : M) : Submodule ℝ (TangentSpace I p) :=
  LinearMap.ker (mvfderiv I t p).toLinearMap

theorem leaf_metric (u v : A.leafSpace p) : A.flatOn p (A.leafSpace p) u v = g p u v :=
  A.flatOn_spatial p _ (fun _ h => h) u v

/-- Every subspace has an orthonormal basis for the positive form. -/
theorem exists_basis : ∃ b : Basis (Fin (finrank ℝ W)) ℝ W,
    ∀ i j, A.flatOn p W (b i) (b j) = if i = j then 1 else 0 := by
  letI := tangent_finite I p
  exact Curvature.exists_ortho_frame (B := (A.flatOn p W).toLinearMap)
    (fun u v => A.flatOn_symm p W u v)
    (fun v hv => A.flatOn_positive p W hv) rfl

variable {r s : ℕ} {ι : Type*} [Fintype ι] {W}

/-- The length of a tensor vanishes only for the zero tensor. -/
theorem length_zero_iff (F : Tensor W r s) : Tensor.metricNorm (A.flatOn p W) F = 0 ↔ F = 0 := by
  obtain ⟨b,hb⟩ := A.exists_basis p W
  refine ⟨fun h => by_contra fun hF => ?_,fun h => by simp [h,Tensor.metricNorm]⟩
  exact (Real.sqrt_pos.mpr (Tensor.metricPair_positive hb hF)).ne' h

end Ambient

namespace Slab

variable {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {z : ℝ × X}

/-- The tangent space of the section, the fibre of the section slots. -/
def sectionSpace (p : M) : Submodule ℝ (TangentSpace I p) :=
  S.ambient.leafSpace p ⊓ LinearMap.ker (g p (S.L p)).toLinearMap

/-- It is spanned by the coordinate fields of the chart. -/
theorem sectionSpace_eq (hz : z ∈ Strip t₀ t₁) :
    S.sectionSpace (S.Ψ z) = LinearMap.range (S.lift z).toLinearMap := by
  ext w
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [SetLike.mem_coe,← S.tangent hz] at h₂
    obtain ⟨v,rfl⟩ := h₂
    have h : v.1 = 0 := (S.push_time hz v).symm.trans h₁
    exact ⟨v.2,congrArg (S.push z) (Prod.ext h.symm rfl)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨S.lift_spatial hz v,S.orthogonal z hz (0,v)⟩

/-- The metric of the section slots is `g(τ)|_{TP_τ}`, which is `γ_τ` in the chart. -/
theorem section_metric (p : M) (u v : S.sectionSpace p) :
    S.ambient.flatOn p (S.sectionSpace p) u v = g p u v :=
  S.ambient.flatOn_spatial p _ (fun w (h : w ∈ S.sectionSpace p) => h.1) u v

theorem section_chart (hz : z ∈ Strip t₀ t₁) (u v : X) :
    S.ambient.flatOn (S.Ψ z) (S.sectionSpace (S.Ψ z))
      ⟨S.lift z u,(S.sectionSpace_eq hz).ge ⟨u,rfl⟩⟩
      ⟨S.lift z v,(S.sectionSpace_eq hz).ge ⟨v,rfl⟩⟩ = S.γ z u v :=
  S.section_metric _ _ _

/-- The pointwise length of an array of complexified tensor fields with slots in `W`. -/
def tensorLength {r s : ℕ} {ι : Type*} [Fintype ι] {W : ∀ p : M, Submodule ℝ (TangentSpace I p)}
    (F : ∀ p, ι → Tensor (W p) r s × Tensor (W p) r s) (p : M) : ℝ :=
  arrayLength (S.ambient.flatOn p (W p)) (F p)

/-- The inequalities `st:short-null:measures` for tensor arrays, for each choice of slots. -/
theorem length_comparison [MeasurableSpace M] [BorelSpace M] {r s : ℕ} {ι : Type*} [Fintype ι]
    {W : ∀ p : M, Submodule ℝ (TangentSpace I p)}
    (F : ∀ p, ι → Tensor (W p) r s × Tensor (W p) r s) (q : ℝ≥0∞) :
    eLpNorm (S.tensorLength F) q S.nullMeasure ≤ eLpNorm (S.tensorLength F) q S.measure ∧
      ∀ m : ℝ, 0 < m → (∀ p ∈ S.carrier, m ≤ lapse I g t p) →
        eLpNorm (S.tensorLength F) q S.measure ≤
          ENNReal.ofReal (m ^ (-(1 / q.toReal))) * eLpNorm (S.tensorLength F) q S.nullMeasure :=
  ⟨S.eLpNorm_null_le _ q,fun _ hm h => S.eLpNorm_le_null hm h _ q⟩

end Slab
end Curvature.Optical.ShortNull
