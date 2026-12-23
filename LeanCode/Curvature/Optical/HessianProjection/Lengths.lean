import Curvature.Optical.AngularGeometry.ScreenNorm
import Curvature.Optical.HessianProjection.OnePhase

/-!
# Lengths of spatial tensors

Definition `st:A-exact:notation`, the metric square-sum lengths. A covariant tensor on a slice is
evaluated on an orthonormal frame of `ker dt`. The values are real or complex, and the length is the
square sum of their moduli. An orthogonal matrix relates two frames, so the length does not depend
on the frame. For a spatial vector it is the metric length.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

open AngularGeometry (frameLength frameLength_sq frameLength_congr frameLength_nonneg one)
open Coarea (NullSetting)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) {p : M}

/-- An orthonormal frame of the tangent space `ker dt` of the slice through `p`. -/
structure SliceFrame (_h : NullSetting (V := V) I g J t P j u) (p : M)
    (e : Fin 3 → TangentSpace I p) : Prop where
  tangent : ∀ i, mvfderiv I t p (e i) = 0
  ortho : ∀ i k, g p (e i) (e k) = if i = k then 1 else 0

/-- Every point has an orthonormal slice frame, and it spans the slice tangent space. -/
theorem exists_frame (p : M) : ∃ e : Fin 3 → TangentSpace I p, SliceFrame h p e ∧
    ∀ X : TangentSpace I p, mvfderiv I t p X = 0 → X = ∑ i, g p X (e i) • e i := by
  obtain ⟨r,x,rfl⟩ : ∃ (r : J) (x : P r), j r x = p := by
    have hp : p ∈ range (j ⟨t p,h.values p⟩) := by
      rw [h.levels]
      rfl
    exact ⟨_,hp⟩
  obtain ⟨B,hB⟩ := (h.toTemporalSlab.slice_metric r).exists_ortho x
  let C := B.reindex (finCongr h.spatial)
  have hC (i k : Fin 3) : inducedField 𝓘(ℝ,V) I (j r) g x (C i) (C k) = if i = k then 1 else 0 := by
    have h₁ := hB ((finCongr h.spatial).symm i) ((finCongr h.spatial).symm k)
    simp only [EmbeddingLike.apply_eq_iff_eq] at h₁
    simp only [C,Basis.reindex_apply]
    exact h₁
  refine ⟨fun i => mfderiv 𝓘(ℝ,V) I (j r) x (C i),⟨fun i => h.toTemporalSlab.dt_slice r x _,hC⟩,
    fun X hX => ?_⟩
  have hx : X ∈ LinearMap.ker (mvfderiv I t (j r x)).toLinearMap := hX
  rw [← h.toTemporalSlab.tangent_eq_ker r x] at hx
  obtain ⟨w,rfl⟩ := hx
  have hw (i : Fin 3) : inducedField 𝓘(ℝ,V) I (j r) g x w (C i) = C.repr w i := by
    conv_lhs => rw [← C.sum_repr w]
    simp only [map_sum,map_smul,sum_apply,smul_apply,hC,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change mfderiv 𝓘(ℝ,V) I (j r) x w = ∑ i, inducedField 𝓘(ℝ,V) I (j r) g x w (C i) •
    mfderiv 𝓘(ℝ,V) I (j r) x (C i)
  conv_lhs => rw [← C.sum_repr w,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hw]

/-- Two slice frames have the same square sums of covectors. -/
theorem SliceFrame.square {e f : Fin 3 → TangentSpace I p} (he : SliceFrame h p e)
    (hf : SliceFrame h p f) (U : TangentSpace I p →L[ℝ] ℝ) :
    ∑ a, U (e a) ^ 2 = ∑ a, U (f a) ^ 2 := by
  obtain ⟨c,hc,hs⟩ := exists_frame h p
  have key {f : Fin 3 → TangentSpace I p} (hf : SliceFrame h p f) :
      ∑ a, U (f a) ^ 2 = ∑ a, U (c a) ^ 2 := by
    let O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a i => g p (f a) (c i)
    let v : Fin 3 → ℝ := fun i => U (c i)
    have h₁ : O * Oᵀ = 1 := by
      ext a b
      rw [Matrix.mul_apply,Matrix.one_apply,← hf.ortho a b]
      conv_rhs => rw [hs _ (hf.tangent b)]
      simp only [map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h₂ : Oᵀ * O = 1 := mul_eq_one_comm.mp h₁
    have h₃ (a : Fin 3) : U (f a) = (O *ᵥ v) a := by
      conv_lhs => rw [hs _ (hf.tangent a)]
      simp only [map_sum,map_smul,smul_eq_mul]
      rfl
    have h₄ : (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,h₂,
        Matrix.one_mulVec]
    simp only [h₃,pow_two]
    exact h₄
  rw [key he,key hf]

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}

/-- The metric square-sum length of a covariant tensor on the slice, with real or complex values. -/
def spatialLength (p : M) (F : E [×k]→L[ℝ] 𝕜) : ℝ :=
  √(∑ a : Fin k → Fin 3, ‖F ((exists_frame h p).choose ∘ a)‖ ^ 2)

/-- The length does not depend on the orthonormal frame. -/
theorem spatialLength_frame {e : Fin 3 → TangentSpace I p} (he : SliceFrame h p e)
    (F : E [×k]→L[ℝ] 𝕜) : spatialLength h p F = √(∑ a : Fin k → Fin 3, ‖F (e ∘ a)‖ ^ 2) := by
  have key (e : Fin 3 → E) : ∑ a : Fin k → Fin 3, ‖F (e ∘ a)‖ ^ 2 =
      frameLength e ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).compContinuousMultilinearMap F) ^ 2 +
        frameLength e ((RCLike.imCLM : 𝕜 →L[ℝ] ℝ).compContinuousMultilinearMap F) ^ 2 := by
    rw [frameLength_sq,frameLength_sq,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.norm_sq_eq_def,pow_two,pow_two]
    rfl
  have hc := (exists_frame h p).choose_spec.1
  rw [spatialLength,key,key,frameLength_congr (V := E) (fun U => hc.square h he U),
    frameLength_congr (V := E) fun U => hc.square h he U]

/-- For a spatial vector the length is the metric length. -/
theorem spatialLength_vector {X : TangentSpace I p} (hX : mvfderiv I t p X = 0) :
    spatialLength h p (one (V := E) (g p X)) = √(g p X X) := by
  obtain ⟨e,he,hs⟩ := exists_frame h p
  rw [spatialLength_frame h he]
  congr 1
  have h₁ : ∑ a : Fin 1 → Fin 3, ‖one (V := E) (g p X) (e ∘ a)‖ ^ 2 = ∑ c, g p X (e c) ^ 2 := by
    refine Eq.trans ?_ ((Equiv.funUnique (Fin 1) (Fin 3)).sum_comp fun c => g p X (e c) ^ 2)
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs,sq_abs]; rfl
  have h₂ : g p X X = ∑ c, g p X (e c) ^ 2 := by
    refine (congrArg (g p X) (hs X hX)).trans ?_
    simp only [map_sum,map_smul,smul_eq_mul,pow_two]
  rw [h₁,h₂]

end Curvature.Optical.HessianProjection
