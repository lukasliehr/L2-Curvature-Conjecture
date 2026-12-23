import Curvature.Elliptic.ReferenceLapse.TensorSix
import Curvature.Tensor.Derivative.Metric

/-!
# The slice inequality for tensors of every valence

For `st:fd152-2:wave-norms`. Lowering a vector slot by the metric is an isometry of the tensor
fibres which commutes with the Levi-Civita derivative. Thus every smooth tensor field with m
vector and l covector slots has the length and the length of the derivative of a covariant field.
The slice inequality `st:fm154-1:tensor-six` for covariant tensors therefore holds in every
valence with the same constant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Strichartz.FixedFace

open CoordinateDensity (Comparable pullback)
open Sobolev (S₃)
open Tensor (RegularOn covariantDerivative covAlong covAt metricPair)

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Basis ι ℝ V} {L : V ≃ₗ[ℝ] Dual ℝ V}

/-- Lowering the first vector slot preserves the metric pairing. -/
theorem metricPair_lower (hs : ∀ u v, L u v = L v u)
    (hb : ∀ i j, L (B i) (B j) = if i = j then 1 else 0) (F G : Tensor V (r+1) s) :
    metricPair L r (s+1) (Tensor.lower L 0 0 F) (Tensor.lower L 0 0 G) =
      metricPair L (r+1) s F G := by
  have he (F : Tensor V (r+1) s) (I : Fin r → ι) (k : ι) (J : Fin s → ι) :
      Tensor.components B r (s+1) (Tensor.lower L 0 0 F) (I,Fin.cons k J) =
        Tensor.components B (r+1) s F (Fin.cons k I,J) := by
    have h := Tensor.lower_components B L hs 0 0 F I J k
    simp only [Fin.insertNth_zero',hb,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true] at h
    exact h
  rw [Tensor.metricPair_ortho hb,Tensor.metricPair_ortho hb,Fintype.sum_prod_type,
    Fintype.sum_prod_type,DivCurl.sum_tuples_succ]
  simp only [DivCurl.sum_tuples_succ,he]
  exact Finset.sum_comm

/-- In an orthonormal basis the pairing is the sum over the values of the first covector slot. -/
theorem metricPair_insert (hb : ∀ i j, L (B i) (B j) = if i = j then 1 else 0)
    (F G : Tensor V r (s+1)) : metricPair L r (s+1) F G =
      ∑ i, metricPair L r s (Tensor.insert 0 (B i) F) (Tensor.insert 0 (B i) G) := by
  simp only [Tensor.metricPair_ortho hb,Fintype.sum_prod_type,DivCurl.sum_tuples_succ,
    Tensor.insert_basis]
  exact Finset.sum_comm

end Algebra

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I₃ ∞ M]
    {g : BilinearField I₃ M} (hg : IsRiemannian I₃ g) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {e : Basis κ ℝ X}

theorem tensorNorm_lower {r s : ℕ} {x : M} (F : Tensor (TangentSpace I₃ x) (r+1) s) :
    hg.tensorNorm (Tensor.lower (hg.flat x) 0 0 F) = hg.tensorNorm F := by
  obtain ⟨B,hB⟩ := hg.exists_ortho x
  exact congrArg Real.sqrt (metricPair_lower (L := hg.flat x) (B := B)
    (fun u v => hg.symm x u v) (fun i j => hB i j) F F)

/-- The Levi-Civita derivative of a lowered field has the length of the derivative. -/
theorem derivative_lower {r s : ℕ} {F : Tensor.Field X M (r+1) s} (hF : RegularOn e ∞ F univ)
    (x : M) :
    hg.tensorNorm (covariantDerivative e hg.toSmoothMetric (hg.toSmoothMetric.lowerSlot 0 0 F) x) =
      hg.tensorNorm (covariantDerivative e hg.toSmoothMetric F x) := by
  obtain ⟨B,hB⟩ := hg.exists_ortho x
  have hb : ∀ i j, hg.flat x (B i) (B j) = if i = j then 1 else 0 := fun i j => hB i j
  refine congrArg Real.sqrt ?_
  rw [metricPair_insert hb,metricPair_insert hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Tensor.covariantDerivative_insert,Tensor.covariantDerivative_insert]
  have h : covAt e hg.toSmoothMetric (hg.toSmoothMetric.lowerSlot 0 0 F) x (B i) =
      Tensor.lower (hg.flat x) 0 0 (covAt e hg.toSmoothMetric F x (B i)) :=
    Tensor.covAlong_lowerSlot hg.toSmoothMetric (fun _ => B i : TangentField X M) isOpen_univ
      (mem_univ x) hF 0 0
  rw [h]
  exact metricPair_lower (L := hg.flat x) (B := B) (fun u v => hg.symm x u v) hb _ _

/-- Every smooth tensor field has the length and the length of the derivative of a smooth
covariant field. -/
theorem exists_covariant : ∀ (m l : ℕ) (F : Tensor.Field X M m l), RegularOn e ∞ F univ →
    ∃ (d : ℕ) (G : Tensor.Field X M 0 d), RegularOn e ∞ G univ ∧
      (∀ x, hg.tensorNorm (G x) = hg.tensorNorm (F x)) ∧
      ∀ x, hg.tensorNorm (covariantDerivative e hg.toSmoothMetric G x) =
        hg.tensorNorm (covariantDerivative e hg.toSmoothMetric F x)
  | 0, l, F, hF => ⟨l,F,hF,fun _ => rfl,fun _ => rfl⟩
  | m+1, l, F, hF => by
    obtain ⟨d,G,hG,h₁,h₂⟩ := exists_covariant m (l+1) (hg.toSmoothMetric.lowerSlot 0 0 F)
      (hg.toSmoothMetric.smooth_lowerSlot e 0 0 hF)
    exact ⟨d,G,hG,fun x => (h₁ x).trans (tensorNorm_lower hg (F x)),
      fun x => (h₂ x).trans (derivative_lower hg hF x)⟩

/-- The length of a smooth tensor field is continuous. -/
theorem tensorNorm_continuous {m l : ℕ} {F : Tensor.Field X M m l} (hF : RegularOn e ∞ F univ) :
    Continuous fun x => hg.tensorNorm (F x) := by
  obtain ⟨d,G,hG,h₁,-⟩ := exists_covariant hg m l F hF
  have h : Continuous fun x => Real.sqrt (metricPair (hg.flat x) 0 d (G x) (G x)) :=
    (Tensor.smooth_metricPair hg.toSmoothMetric hG hG).continuous.sqrt
  exact h.congr h₁

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (z : Diffeomorph I₃ I₃ M X ∞) {Λ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ X) (hΛ : 1 ≤ Λ) (h : Comparable (pullback g z.symm) Λ)

include z hΛ h in
/-- **Lemma** `st:fm154-1:tensor-six` for smooth tensors with m vector and l covector slots. -/
theorem mixed_six {m l : ℕ} {F : Tensor.Field X M m l} (hF : RegularOn e ∞ F univ)
    (hN : eLpNorm (fun x => hg.tensorNorm (F x)) 2 (hg.volumeMeasure b) < ⊤ ∨
      eLpNorm (fun x => hg.tensorNorm (F x)) 4 (hg.volumeMeasure b) < ⊤) :
    eLpNorm (fun x => hg.tensorNorm (F x)) 6 (hg.volumeMeasure b) ≤
      ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
        eLpNorm (fun x => hg.tensorNorm (covariantDerivative e hg.toSmoothMetric F x)) 2
          (hg.volumeMeasure b) := by
  obtain ⟨d,G,hG,h₁,h₂⟩ := exists_covariant hg m l F hF
  simp only [← h₁] at hN ⊢
  simp only [← h₂]
  exact Elliptic.ReferenceLapse.tensor_six hg z b hΛ h hG hN

include z hΛ h in
/-- The slice inequality for smooth tensors which vanish off a compact set. -/
theorem compact_six {m l : ℕ} {F : Tensor.Field X M m l} (hF : RegularOn e ∞ F univ)
    {Q : Set M} (hQ : IsCompact Q) (h₀ : ∀ x ∉ Q, F x = 0) :
    eLpNorm (fun x => hg.tensorNorm (F x)) 6 (hg.volumeMeasure b) ≤
      ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
        eLpNorm (fun x => hg.tensorNorm (covariantDerivative e hg.toSmoothMetric F x)) 2
          (hg.volumeMeasure b) := by
  haveI : IsLocallyFiniteMeasure (hg.volumeMeasure b) :=
    (hg.toSmoothMetric.volumeMeasure_properties b).1
  haveI : T2Space M := z.toHomeomorph.isEmbedding.t2Space
  have hc : HasCompactSupport fun x => hg.tensorNorm (F x) := HasCompactSupport.intro hQ
    fun x hx => by
      rw [h₀ x hx]
      exact (congrArg Real.sqrt (map_zero _)).trans Real.sqrt_zero
  exact mixed_six hg z b hΛ h hF
    (.inl ((tensorNorm_continuous hg hF).memLp_of_hasCompactSupport hc).2)

end Curvature.Strichartz.FixedFace
