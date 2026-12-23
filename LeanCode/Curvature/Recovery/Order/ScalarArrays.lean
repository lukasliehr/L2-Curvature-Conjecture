import Curvature.DivCurl.Notation.Components
import Curvature.Green.Laplacian.Hessian
import Curvature.LeafHessian.Frame
import Curvature.LeafInverse.Smooth
import Curvature.Recovery.Order.FamilyArrays
import Curvature.Recovery.Order.Scalar

/-!
# The scalar estimates (LB2) for smooth arrays

For `st:fd176-1:energy` and `st:fd176-1:upgrade`. The gradient estimate is applied to every entry of
an array with the equation `ΔU = G + ∑ e_i Y_i`. Classical derivatives are weak, and compact tests
identify the pointwise equation with the equation in distributions. The Hessian estimate in `L³`
concerns the covariant Hessian. In the orthonormal frame
`d_i d_j f = ∇²f(e_i,e_j) + (A_i)^h_j d_h f`, so the ordered second derivatives differ from it by a
product of the connection with the gradient.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Level Setting)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_nonneg arrayNorm_sq tensorBlock)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open Optical.FixedFace (Dominated)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-! ### The ordered and the covariant Hessian -/

/-- The products of the rotation coefficients with a gradient. -/
theorem rotation_le (f : M → ℝ) (p : M) :
    arrayNorm (fun a : Fin 3 × Fin 3 × Unit => ∑ l, C.r a.1 p l a.2.1 * C.d f p l) ≤
      arrayNorm (spatialField C p) * arrayNorm (grad C (single f) p) := by
  have hg : arrayNorm (grad C (single f) p) ^ 2 = ∑ l, C.d f p l ^ 2 := by
    rw [arrayNorm_sq,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ => Fintype.sum_unique _
  have hs {F : Fin 4 → ℝ} (hF : ∀ α, 0 ≤ F α) : ∑ l : Fin 3, F l.succ ≤ ∑ α, F α := by
    rw [Fin.sum_univ_succ (n := 3)]
    exact le_add_of_nonneg_left (hF 0)
  refine le_of_sq_le_sq ?_ (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
  rw [mul_pow,hg,arrayNorm_sq,arrayNorm_sq]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun l => C.r a.1 p l a.2.1) fun l => C.d f p l).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ y : Fin 3 × Unit, ∑ l, C.r i p l y.1 ^ 2
      = ∑ l : Fin 3, ∑ k : Fin 3, C.A i.succ p l.succ k.succ ^ 2 := by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
        refine Eq.trans ?_ Finset.sum_comm
        exact Fintype.sum_unique _
    _ ≤ ∑ l : Fin 3, ∑ β, C.A i.succ p l.succ β ^ 2 :=
        Finset.sum_le_sum fun l _ => hs (F := fun β => C.A i.succ p l.succ β ^ 2)
          fun _ => sq_nonneg _
    _ ≤ ∑ α, ∑ β, C.A i.succ p α β ^ 2 := hs (F := fun α => ∑ β, C.A i.succ p α β ^ 2)
          fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ y : Fin 4 × Fin 4, spatialField C p (i,y) ^ 2 :=
        (Fintype.sum_prod_type fun y : Fin 4 × Fin 4 => spatialField C p (i,y) ^ 2).symm

section Level

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ}
  {j : N → M} (L : Level I 𝓘(ℝ,X) t s j)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N] in
include L in
theorem leaf_restrict_smooth {f : M → ℝ} (hf : SmoothScalar I f) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ fun y => f (j y) :=
  (Coarea.scalar_contMDiff hf).comp L.smooth

/-- The length of the covariant Hessian on a leaf by the adapted frame. -/
theorem hessian_length {f : M → ℝ} (hf : SmoothScalar I f) (x : N) :
    (C.spatial L).tensorNorm (Tensor.hessian Initial.basis (C.spatial L).toSmoothMetric
      (fun y => f (j y)) x) =
        arrayNorm fun a : Fin 3 × Fin 3 × Unit => C.spatialHessian f a.1 a.2.1 (j x) := by
  haveI := tangent_finite 𝓘(ℝ,X) x
  refine (DivCurl.tensorNorm_block (L := (C.spatial L).flat x) (b := C.leafFrame L x)
    (fun i k => C.leafFrame_orthonormal L x i k) _).trans (congrArg Real.sqrt ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_unique]
  refine congrArg (· ^ 2) ?_
  have hh := Green.hessian_tensor (C.spatial L).toSmoothMetric Initial.basis isOpen_univ
    ((leaf_restrict_smooth L hf).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn (mem_univ x)
  rw [hh,tensorBlock,Matrix.of_apply,Tensor.components_eq_evaluate,Tensor.ofFormField,
    Tensor.ofBilinear_apply]
  refine Eq.trans ?_ (C.spatialHessian_eq L hf i k x).symm
  rw [← C.leafFrame_apply L,← C.leafFrame_apply L]
  rfl

/-- `d_i d_k f = ∇²f(e_i,e_k) + (A_i)^h_k d_h f` -/
theorem second_le_hessian {f : M → ℝ} (hf : SmoothScalar I f) (x : N) :
    arrayNorm (jet C 2 (single f) (j x)) ≤
      (C.spatial L).tensorNorm (Tensor.hessian Initial.basis (C.spatial L).toSmoothMetric
        (fun y => f (j y)) x) +
      arrayNorm (spatialField C (j x)) * arrayNorm (grad C (single f) (j x)) := by
  have he : grad C (grad C (single f)) (j x) =
      (fun a : Fin 3 × Fin 3 × Unit => C.spatialHessian f a.1 a.2.1 (j x)) +
        fun a => ∑ l, C.r a.1 (j x) l a.2.1 * C.d f (j x) l := funext fun ⟨i,k,_⟩ => by
    change C.d (fun q => C.d f q k) (j x) i = C.spatialHessian f i k (j x) + _
    rw [Setting.spatialHessian]
    exact (sub_add_cancel _ _).symm
  rw [jet_two,hessian_length C L hf x,he]
  exact (arrayNorm_add _ _).trans (add_le_add_right (rotation_le C f (j x)) _)

variable [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {κ : Type*} [Fintype κ]
  {K : ℝ} {p r : ℝ≥0∞} {U : M → κ → ℝ} (hU : SmoothArray I U)
include hU

/-- The Hessian estimate of (LB2) in `L³` for the ordered second derivatives of a smooth array. -/
theorem level_hessian (h : ScalarBounds (C.spatial L) (spatialFrame C L) K)
    (h₁ : levelSize C L 3 (grad C U) < ⊤) (h₂ : levelSize C L 3 (lapField C U) < ⊤) :
    levelSize C L 3 (jet C 2 U) ≤ (Fintype.card κ : ℝ≥0∞) *
      (ENNReal.ofReal K * (levelSize C L 3 (lapField C U) + levelSize C L 3 (grad C U)) +
        levelSize C L 3 (tensorField (spatialField C) (grad C U))) := by
  refine (level_le_entries C L (by norm_num) hU _).trans (sum_entries_le fun b => ?_)
  have hj := L.smooth.continuous
  have hA : SmoothArray I (spatialField C) := (fields_smooth C).1
  have hm : Measurable fun x => arrayNorm (jet C 2 (entryField U b) (j x)) :=
    level_measurable hj ((entryField_smooth hU b).jet 2)
  have ht : Measurable fun x => arrayNorm (tensorField (spatialField C) (grad C U) (j x)) :=
    level_measurable hj (hA.tensor hU.grad)
  have hh := h.hessian _ (leaf_entry_smooth L hU b) (memLp_slope C L hU b h₁)
    (by rw [laplacian_entry C L hU b]; exact memLp_entry C L hU.lapField b h₂)
  rw [laplacian_entry C L hU b,slope_entry C L hU b] at hh
  have hv : Measurable fun x => (C.spatial L).tensorNorm (Tensor.hessian Initial.basis
      (C.spatial L).toSmoothMetric (fun y => U (j y) b) x) := by
    refine (congrArg Measurable (funext fun x => hessian_length C L (hU b) x)).mpr ?_
    refine measurable_length ?_
    refine Continuous.measurable (continuous_pi fun a => ?_)
    have hs : SmoothScalar I fun q => C.spatialHessian (fun q => U q b) a.1 a.2.1 q := by
      refine (((hU b).directional (C.smooth _)).directional (C.smooth _)).sub ?_
      exact SmoothScalar.sum _ fun l => (C.smooth_A _ _ _).mul ((hU b).directional (C.smooth _))
    exact (leaf_restrict_smooth L hs).continuous
  refine (eLpNorm_mono_real fun x => ?_).trans ((eLpNorm_add_le hv.aestronglyMeasurable
    ht.aestronglyMeasurable (by norm_num)).trans (add_le_add (hh.trans (mul_le_mul_right
      (add_le_add (entry_norm_le C L _ b) (level_entry_le C L U _ b)) _)) le_rfl))
  rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
  refine (second_le_hessian C L (hU b) x).trans (add_le_add_right ?_ _)
  change _ ≤ arrayNorm (tensorField (spatialField C) (grad C U) (j x))
  rw [tensor_length]
  exact mul_le_mul_of_nonneg_left (words_entry_le C _ U (j x) b) (arrayNorm_nonneg _)

/-- The gradient estimate of (LB2) for a smooth array with the equation `ΔU = G + ∑ e_i Y_i`. -/
theorem level_frame [T2Space N] (h : ScalarBounds (C.spatial L) (spatialFrame C L) K)
    (hpr : p = 2 ∧ r = 6/5 ∨ p = 3 ∧ r = 3/2) {G : M → κ → ℝ} {Y : M → Fin 3 × κ → ℝ}
    (hG : SmoothArray I G) (hY : SmoothArray I Y)
    (he : ∀ x b, lapField C U (j x) b = G (j x) b + ∑ i, C.d (fun q => Y q (i,b)) (j x) i)
    (h₀ : levelSize C L 6 U < ⊤) (h₁ : levelSize C L 2 (grad C U) < ⊤)
    (h₂ : levelSize C L r G < ⊤) (h₃ : levelSize C L p Y < ⊤) :
    levelSize C L p (grad C U) ≤
      (Fintype.card κ : ℝ≥0∞) * (ENNReal.ofReal K * (levelSize C L r G + levelSize C L p Y)) := by
  have hp : 1 ≤ p := by rcases hpr with ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> norm_num
  refine (level_le_entries C L hp hU _).trans (sum_entries_le fun b => ?_)
  let B (x : N) : X := WithLp.toLp 2 fun i => Y (j x) (i,b)
  have hB (i : Fin 3) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ fun x => B x i := leaf_entry_smooth L hY (i,b)
  have hn (x : N) : ‖B x‖ ≤ arrayNorm (Y (j x)) := by
    rw [← DivCurl.arrayNorm_eq]
    refine le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
    rw [arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun b => Y (j x) (i,b) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have hBc : Continuous B := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (hB i).continuous)
  have hBn : eLpNorm B p (volumeMeasure (C.spatial L)) ≤ levelSize C L p Y :=
    eLpNorm_mono_real hn
  have hq : LeafInverse.LeafEquation (spatialFrame C L) (C.spatial L) 1
      (mvfderiv 𝓘(ℝ,X) fun x => U (j x) b) (fun x => G (j x) b) B := by
    refine (LeafInverse.leafEquation_one_iff (spatialFrame C L) (C.spatial L) hB
      (leaf_entry_smooth L hU b) (leaf_entry_smooth L hG b).continuous).mpr fun x => ?_
    rw [laplacian_entry C L hU b]
    refine (he x b).trans (congrArg (G (j x) b + ·) (Finset.sum_congr rfl fun i _ => ?_))
    exact (along_restrict C L (hY (i,b)) i x).symm
  have hh := h.gradient p r hpr 1 (.inr rfl) _ _
    (LeafHessian.classical_differential _ (leaf_entry_smooth L hU b)) (memLp_entry C L hU b h₀)
    (memLp_slope C L hU b h₁) _ B (memLp_entry C L hG b h₂)
    ⟨hBc.aestronglyMeasurable,hBn.trans_lt h₃⟩ hq
  exact (slope_entry C L hU b).symm.trans_le (hh.trans (mul_le_mul_right
    (add_le_add (entry_norm_le C L G b) hBn) _))

end Level

/-! ### Families of leaves -/

namespace FamilyArray

variable {Λ : SpatialConstants} {m : ℕ} {ι : Type*} {u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m}
  {κ : Type*} [Fintype κ] {p r : ℝ≥0∞} {j : ℕ}
  (hu : ∀ i, ScalarBounds ((u i).C.spatial (u i).level) (spatialFrame (u i).C (u i).level)
    Λ.scalar)
include hu

/-- The second derivatives of `d^jU` in `L³`. -/
theorem hessian_row (U : FamilyArray u κ) (h₁ : ∀ i, U.row 3 (j + 1) i < ⊤)
    (h₂ : ∀ i, (U.jets j).lap.row 3 0 i < ⊤) : U.row 3 (j + 2) ≲ fun i =>
      (U.jets j).lap.row 3 0 i + U.row 3 (j + 1) i +
        ((connection u).tensor (U.jets j).grad).row 3 0 i := by
  refine .le_of (fun i => ?_) (((((Dominated.refl fun i => (U.jets j).lap.row 3 0 i +
    U.row 3 (j + 1) i).scale Λ.scalar).le_right fun _ => le_self_add).add
      (.of_le fun _ => le_add_self)).natCast_mul (Fintype.card ((Fin j → Fin 3) × κ)))
  have hz := (U.jets j).lap.row_zero 3 i
  have ht := ((connection u).tensor (U.jets j).grad).row_zero 3 i
  have hg := (u i).grad_jets 3 j (U.val i)
  have h := level_hessian (u i).C (u i).level ((U.smooth i).jet j) (hu i)
    (hg.trans_lt (h₁ i)) (hz.symm.trans_lt (h₂ i))
  refine (((u i).jets_jet 3 j (U.val i) 2).trans
    (congrArg ((u i).jets 3 · (U.val i)) (add_comm 2 j))).symm.trans_le (h.trans_eq ?_)
  rw [hz,ht]
  exact congrArg (fun a => (Fintype.card ((Fin j → Fin 3) × κ) : ℝ≥0∞) *
    (ENNReal.ofReal Λ.scalar * ((u i).norm 3 ((U.jets j).lap.val i) + a) +
      (u i).norm 3 (((connection u).tensor (U.jets j).grad).val i))) hg

/-- The gradient estimate for an array with the equation `ΔU = G + ∑ e_i Y_i`. -/
theorem frame_row (hpr : p = 2 ∧ r = 6/5 ∨ p = 3 ∧ r = 3/2) (U G : FamilyArray u κ)
    (Y : FamilyArray u (Fin 3 × κ))
    (he : ∀ i (x : (u i).leaf) b, U.lap.val i ((u i).map x) b = G.val i ((u i).map x) b +
      ∑ l, (u i).C.d (fun q => Y.val i q (l,b)) ((u i).map x) l)
    (h₀ : ∀ i, U.row 6 0 i < ⊤) (h₁ : ∀ i, U.row 2 1 i < ⊤) (h₂ : ∀ i, G.row r 0 i < ⊤)
    (h₃ : ∀ i, Y.row p 0 i < ⊤) : U.row p 1 ≲ fun i => G.row r 0 i + Y.row p 0 i := by
  refine .le_of (fun i => ?_) (((Dominated.refl _).scale Λ.scalar).natCast_mul (Fintype.card κ))
  have := SpatialDatum.leaf_hausdorff (u i).h (u i).chart (u i).time
  have h := level_frame (u i).C (u i).level (U.smooth i) (hu i) hpr (G.smooth i) (Y.smooth i)
    (he i) ((U.row_zero 6 i).symm.trans_lt (h₀ i))
    (((u i).jets_one 2 (U.val i)).symm.trans_lt (h₁ i)) ((G.row_zero r i).symm.trans_lt (h₂ i))
    ((Y.row_zero p i).symm.trans_lt (h₃ i))
  refine ((u i).jets_one p (U.val i)).trans_le (h.trans_eq ?_)
  rw [G.row_zero,Y.row_zero]
  rfl

end FamilyArray

end Curvature.Recovery
