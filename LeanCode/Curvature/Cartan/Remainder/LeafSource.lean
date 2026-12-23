import Curvature.Cartan.Remainder.SourceForm
import Curvature.Green.Energy.Integrability
import Curvature.LeafInverse.Smooth
import Curvature.Recovery.Order.LeafArrays

/-!
# The divergence form on a leaf

Steps 2 and 4 of `st:a20-cartan-remainder:window`. The frame components `F_i` of an array on the
slab give the smooth covector `∑ F_i θ^i` on each leaf, where `θ^i` is dual to the leaf frame. Its
divergence is `∑ d_iF_i - ∑ β_i F_i`, since the leaf connection is the rotation block of `A`.
Therefore each entry of an array whose Laplacian splits satisfies the scalar equation of
`st:round5-TE:weak-endpoint` on the leaf, with the pointwise bounds of the splitting.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Connection (Level Setting)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Green (Covector SmoothCovector covectorLength sharp)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (frameDivergence traceTerm)
open Recovery (SmoothArray lapField spatialFrame)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
  [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ} {j : N → M} (L : Level I 𝓘(ℝ,X) t s j)

/-- The divergence of a leaf frame vector is the trace of the rotation coefficients. -/
theorem leaf_trace (i : Fin 3) (x : N) :
    (spatialFrame C L).trace (C.spatial L) i x = -C.beta i (j x) := by
  have he (i : Fin 3) : (fun x => (spatialFrame C L).e x i) = C.leafE 𝓘(ℝ,X) j i :=
    funext fun x => C.leafFrame_apply L x i
  rw [LeafInverse.Frame.trace_eq,Connection.Setting.beta,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (spatialFrame C L).e x k = C.leafE 𝓘(ℝ,X) j k x := C.leafFrame_apply L x k
  rw [LeafInverse.Frame.rotation,he i,hk,C.leafDerivative_frame L,map_sum]
  simp only [_root_.sum_apply,map_smul,_root_.smul_apply,C.leafE_gram L,smul_eq_mul,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact (C.skew_entries (j x) _).2.1 k i

/-- The covector on the leaf with the frame components `F_i`. -/
def leafForm (F : M → Fin 3 → ℝ) : Covector N := fun x =>
  inducedField 𝓘(ℝ,X) I j g x (∑ i, F (j x) i • (spatialFrame C L).e x i)

variable {F : M → Fin 3 → ℝ}

theorem sharp_leafForm : sharp (inducedField 𝓘(ℝ,X) I j g) (leafForm C L F) =
    fun x => ∑ i, F (j x) i • (spatialFrame C L).e x i :=
  funext fun x => ((C.spatial L).toSmoothMetric.invertible x).inverse_apply_self _

/-- The metric length is the length of the frame components. -/
theorem leafForm_length (x : N) :
    covectorLength (inducedField 𝓘(ℝ,X) I j g) (leafForm C L F) x = arrayNorm (F (j x)) := by
  rw [← sq_eq_sq₀ (LeafInverse.Frame.length_nonneg _ x) (arrayNorm_nonneg _),
    (spatialFrame C L).length_sq (C.spatial L),arrayNorm_sq]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  have ho (k : Fin 3) : inducedField 𝓘(ℝ,X) I j g x ((spatialFrame C L).e x k)
      ((spatialFrame C L).e x i) = if k = i then 1 else 0 := (spatialFrame C L).ortho x k i
  change inducedField 𝓘(ℝ,X) I j g x (∑ k, F (j x) k • (spatialFrame C L).e x k)
    ((spatialFrame C L).e x i) = _
  rw [map_sum]
  simp only [_root_.sum_apply,map_smul,_root_.smul_apply,ho,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

variable (hF : SmoothArray I F)
include hF

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N] in
include L in
theorem leaf_component_smooth (i : Fin 3) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ fun x => F (j x) i :=
  (Coarea.scalar_contMDiff (hF i)).comp L.smooth

theorem leafForm_smooth : SmoothCovector (leafForm C L F) := by
  rw [Green.smoothCovector_iff (C.spatial L),sharp_leafForm]
  exact ContMDiff.sum_section fun i _ =>
    (leaf_component_smooth L hF i).smul_section ((spatialFrame C L).regular i)

variable [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

/-- The divergence on the leaf is the frame divergence on the slab. -/
theorem leafForm_delta (x : N) :
    Green.delta (C.spatial L) (leafForm C L F) x = C.divSpace (fun i q => F q i) (j x) := by
  have h := LeafInverse.divergence_frame (spatialFrame C L) (C.spatial L)
    (B := fun x => WithLp.toLp 2 fun i => F (j x) i) (leaf_component_smooth L hF) x
  have hd : frameDivergence (spatialFrame C L) (fun x => WithLp.toLp 2 fun i => F (j x) i) x =
      ∑ i, C.d (fun q => F q i) (j x) i :=
    Finset.sum_congr rfl fun i _ => Recovery.along_restrict C L (hF i) i x
  have ht : traceTerm (spatialFrame C L) (C.spatial L)
      (fun x => WithLp.toLp 2 fun i => F (j x) i) x = -∑ l, C.beta l (j x) * F (j x) l := by
    rw [traceTerm,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [leaf_trace C L,neg_mul]
  rw [Green.delta,sharp_leafForm]
  refine h.trans ?_
  rw [hd,ht,← sub_eq_add_neg]
  rfl

omit hF F in
/-- An entry of an array with the splitting `ΔW = div F + G` solves the scalar equation on the
leaf. -/
theorem leaf_equation {κ : Type*} [Fintype κ] {W : M → κ → ℝ} (hW : SmoothArray I W)
    {m n : M → ℝ} {c : ℝ} (h : Splits C m n c (lapField C W)) (b : κ) :
    ∃ (q : Covector N) (f : N → ℝ), SmoothCovector q ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ f ∧
      (∀ x, laplacian (C.spatial L) (fun x => W (j x) b) x = Green.delta (C.spatial L) q x + f x) ∧
      (∀ x, covectorLength (inducedField 𝓘(ℝ,X) I j g) q x ≤ c * m (j x)) ∧
        ∀ x, |f x| ≤ c * n (j x) := by
  obtain ⟨F,G,hF,hG,he,h₁,h₂⟩ := h
  refine ⟨leafForm C L fun q i => F q (i,b),fun x => G (j x) b,
    leafForm_smooth C L (F := fun q i => F q (i,b)) fun i => hF (i,b),
      (Coarea.scalar_contMDiff (hG b)).comp L.smooth,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [leafForm_delta C L (F := fun q i => F q (i,b)) (fun i => hF (i,b)),
      Recovery.laplacian_entry C L hW b]
    exact congrFun (he (j x)) b
  · rw [leafForm_length C L]
    refine le_trans ?_ (h₁ (j x))
    exact subarray_le (e := fun i : Fin 3 => (i,b)) (fun i i' h => congrArg Prod.fst h) _
  · refine le_trans ?_ (h₂ (j x))
    refine abs_le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
    rw [arrayNorm_sq]
    exact Finset.single_le_sum (f := fun b => G (j x) b ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)

end Curvature.Cartan.Remainder
