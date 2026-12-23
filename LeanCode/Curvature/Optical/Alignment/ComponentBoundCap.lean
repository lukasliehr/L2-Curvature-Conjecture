import Curvature.Optical.Alignment.ComponentBound
import Curvature.Optical.Alignment.ConnectionsCap

/-!
# The section derivative of the angular frame components on a single slice

The bound of Lemma `st:fd115-3:component-identity` for `S = 0`. The proof is the one for the slab
with the spatial derivative of W on the slice in place of its observer derivative.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Optical.AngularGeometry (one frameLength frameLength_eq frameLength_nonneg)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form)
open ScreenRules (chartNabla)
open Strategy.Provisional (FaceLabels)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ}

/-- A covariant field of the slice as a field in the labels y of the section of level c. -/
def capPlane (X : FaceLabels ≃ₘ[ℝ] Space) (c : ℝ) {k : ℕ} (F : Space → Space [×k]→L[ℝ] ℝ)
    (y : R₂) : Tensor R₂ 0 k :=
  (Tensor.components Sharp.Frame.basis 0 k).symm fun ij =>
    F (X (c,y)) fun a => fderiv ℝ X (c,y) (0,Sharp.Frame.basis (ij.2 a))

/-- The orthonormal frame of the leaf as vectors of the slice. -/
def capScreen (L : Sharp.Frame.Leaf K) (X : FaceLabels ≃ₘ[ℝ] Space) (c : ℝ) (y : R₂)
    (i : Fin 2) : Space := fderiv ℝ X (c,y) (0,L.e y i)

theorem capPlane_norm (L : Sharp.Frame.Leaf K) (X : FaceLabels ≃ₘ[ℝ] Space) (c : ℝ) {k : ℕ}
    (F : Space → Space [×k]→L[ℝ] ℝ) (y : R₂) :
    ‖Sharp.Frame.components (L.e y) 0 k (capPlane X c F y)‖ =
      frameLength (capScreen L X c y) (F (X (c,y))) :=
  norm_along (F (X (c,y))) ((fderiv ℝ X (c,y)).comp (ContinuousLinearMap.inr ℝ ℝ R₂)) (L.e y)

namespace CapBackground
variable (B : CapBackground Λ) (σ : Sign) (θ : Sphere) (v : planeAt θ) (x : Space)

/-- The section differential `d_Pw_i` as a covariant field of the slice. -/
def compD (i : Fin 3) : Space → Space [×1]→L[ℝ] ℝ := fun x =>
  one ((fderiv ℝ (B.comp σ θ v i) x).comp ((B.phase σ).proj x θ))

theorem comp_smooth (i : Fin 3) : ContDiff ℝ ∞ (B.comp σ θ v i) :=
  ((contDiffOn_univ.mp B.metric_on.smooth).clm_apply (B.W_smooth σ θ v)).clm_apply (B.smooth_E i)

theorem comp_frame_deriv (i m : Fin 3) : fderiv ℝ (B.comp σ θ v i) x (B.E m x) =
    form B.g x ((B.phase σ).nabla (fun q => (B.phase σ).W q θ v) x (B.E m x)) (B.E i x) +
      ∑ l : Fin 3, B.spatialArray (m,l,i) x * B.comp σ θ v l x := by
  have h₁ : fderiv ℝ (B.comp σ θ v i) x (B.E m x) =
      form B.g x (chartNabla (form B.g) (B.W σ θ v) x (B.E m x)) (B.E i x) +
        form B.g x (B.W σ θ v x) (chartNabla (form B.g) (B.E i) x (B.E m x)) :=
    B.metric_on.vector_compatible (mem_univ x) (B.E m x)
      ((B.W_smooth σ θ v).differentiable (by simp) x) ((B.smooth_E i).differentiable (by simp) x)
  rw [h₁,← B.nabla_flat σ x (B.W_smooth σ θ v),B.frame_pair_slice σ θ v x i]
  congr 1
  rw [Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [B.ortho,if_pos rfl,one_mul]
  · intro j _ hj
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [B.ortho,if_neg hj.symm,zero_mul,zero_mul]
  · exact fun h => (h (Finset.mem_univ m)).elim

theorem comp_slice_le {k : ℝ}
    (hW : √(form B.g x (B.W σ θ v x) (B.W σ θ v x)) ≤ k) (i : Fin 3) :
    √(∑ m, fderiv ℝ (B.comp σ θ v i) x (B.E m x) ^ 2) ≤
      B.lengthW σ θ v x + k * √(∑ I, B.spatialArray I x ^ 2) := by
  have h₀ : √(∑ l, B.comp σ θ v l x ^ 2) ≤ k := by
    rw [show ∑ l, B.comp σ θ v l x ^ 2 = form B.g x (B.W σ θ v x) (B.W σ θ v x) from
      parseval_frame (g := form B.g x) (E := fun i => B.E i x) (B.ortho x) (B.W σ θ v x)]
    exact hW
  simp only [B.comp_frame_deriv σ θ v x]
  refine (row_add _ _).trans (add_le_add ?_
    ((row_product (fun I => B.spatialArray I x) (fun l => B.comp σ θ v l x) i).trans
      (mul_le_mul_of_nonneg_right h₀ (Real.sqrt_nonneg _))))
  exact Real.sqrt_le_sqrt (column_le (fun I : Fin 3 × Fin 3 => form B.g x
    ((B.phase σ).nabla (fun q => (B.phase σ).W q θ v) x (B.E I.1 x)) (B.E I.2 x)) i)

theorem compD_le (i : Fin 3) {e : Fin 2 → Space}
    (hn : ∀ a, form B.g x (e a) (B.V σ θ x) = 0)
    (he : ∀ a b, form B.g x (e a) (e b) = if a = b then 1 else 0) :
    frameLength e (B.compD σ θ v i x) ≤ √(∑ m, fderiv ℝ (B.comp σ θ v i) x (B.E m x) ^ 2) := by
  have h₁ (a : Fin 2) : B.compD σ θ v i x (e ∘ fun _ => a) =
      fderiv ℝ (B.comp σ θ v i) x (e a) :=
    congrArg (fderiv ℝ (B.comp σ θ v i) x) ((B.phase σ).proj_eq x θ (hn a))
  have h₂ : frameLength e (B.compD σ θ v i x) =
      √(∑ a, fderiv ℝ (B.comp σ θ v i) x (e a) ^ 2) := by
    rw [frameLength_eq]
    refine congrArg Real.sqrt ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (h₁ a)
  rw [h₂]
  refine Real.sqrt_le_sqrt (covector_bessel (g := form B.g x) (E := fun i => B.E i x) (B.ortho x)
    ((B.phase σ).form_symm x) (fun u => ?_) he _)
  by_cases hu : u = 0
  · rw [hu,map_zero]
  · exact ((B.phase σ).form_pos x hu).le

end CapBackground

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The phase is constant on the section, so its differential vanishes on tangent vectors. -/
theorem phase_tangent (y w : R₂) : fderiv ℝ (fun q => -D.v σ (q,θ)) (D.graph σ θ (c,y))
    (fderiv ℝ (D.graph σ θ) (c,y) (0,w)) = 0 := by
  have hφ : DifferentiableAt ℝ (fun q => -D.v σ (q,θ)) (D.graph σ θ (c,y)) :=
    ((D.phase σ).phase_slice θ).contDiff.differentiable (by simp) _
  have h := hφ.hasFDerivAt.comp y (((D.graph σ θ).contDiff.differentiable (by simp)
    (c,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) c y))
  have he : (fun q => -D.v σ (q,θ)) ∘ (D.graph σ θ ∘ fun z : R₂ => (c,z)) = fun _ => -c :=
    funext fun z => congrArg Neg.neg (D.graph_level σ θ (c,z))
  rw [he] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_const (-c) y)) w

/-- The leaf frame is tangent to the section. -/
theorem screen_normal (y : R₂) (a : Fin 2) :
    form D.g (D.graph σ θ (c,y)) (capScreen (D.leaf σ θ c) (D.graph σ θ) c y a)
      (D.V σ θ (D.graph σ θ (c,y))) = 0 := by
  let H := D.phase σ
  let x := D.graph σ θ (c,y)
  let u := capScreen (D.leaf σ θ c) (D.graph σ θ) c y a
  have h₁ : form D.g x (H.slope x θ) u = 0 := by
    refine (H.slope_pair x θ u).trans ?_
    have h₂ : mvfderiv 𝓘(ℝ,Space) (fun q => -D.v σ (q,θ)) x =
        fderiv ℝ (fun q => -D.v σ (q,θ)) x := by
      rw [mvfderiv,mfderiv_eq_fderiv]
      rfl
    exact (congrArg (fun L : Space →L[ℝ] ℝ => L u) h₂).trans (D.phase_tangent σ θ c y _)
  rw [H.slope_eq x θ,map_neg,map_smul,_root_.neg_apply,_root_.smul_apply,smul_eq_mul,
    neg_eq_zero] at h₁
  exact (H.form_symm x _ _).trans
    ((mul_eq_zero.mp h₁).resolve_left (inv_ne_zero (H.b_pos x θ).ne'))

theorem screen_ortho (y : R₂) (a b : Fin 2) :
    form D.g (D.graph σ θ (c,y)) (capScreen (D.leaf σ θ c) (D.graph σ θ) c y a)
      (capScreen (D.leaf σ θ c) (D.graph σ θ) c y b) = if a = b then 1 else 0 :=
  (D.leaf_metric σ θ c y _ _).symm.trans ((D.leaf σ θ c).ortho y a b)

/-- The components of `∇W` in the common frame are continuous on the slice. -/
theorem lengthW_continuous (v : planeAt θ) : Continuous (D.lengthW σ θ v) := by
  refine (continuous_finsetSum _ fun I _ => Continuous.pow ?_ 2).sqrt
  have h₁ : Continuous fun x => fderiv ℝ (D.comp σ θ v I.2) x (D.E I.1 x) :=
    ((D.comp_smooth σ θ v I.2).continuous_fderiv (by simp)).clm_apply (D.smooth_E I.1).continuous
  have h₂ : Continuous fun x => ∑ l : Fin 3, D.spatialArray (I.1,l,I.2) x * D.comp σ θ v l x :=
    continuous_finsetSum _ fun l _ => (D.spatialArray_smooth (I.1,l,I.2)).continuous.mul
      (D.comp_smooth σ θ v l).continuous
  refine (h₁.sub h₂).congr fun x => ?_
  rw [Pi.sub_apply,D.comp_frame_deriv σ θ v x I.2 I.1,add_sub_cancel_right]

/-- The second assertion of `st:fd115-3:component-identity` for `S = 0`. -/
theorem component_bound {v : planeAt θ} (hv : ‖v‖ = 1) (i : Fin 3) :
    eLpNorm (fun y => ‖Sharp.Frame.components ((D.leaf σ θ c).e y) 0 1
      (capPlane (D.graph σ θ) c (D.compD σ θ v i) y)‖) 2 volume ≤
        ENNReal.ofReal (componentConstant K * η) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hη := D.range.1
  have hX : Continuous fun y : R₂ => D.graph σ θ (c,y) :=
    (D.graph σ θ).continuous.comp (continuous_const.prodMk continuous_id)
  let A : R₂ → ℝ := fun y => √(∑ I, D.spatialArray I (D.graph σ θ (c,y)) ^ 2)
  have ha : Continuous fun y : R₂ => D.lengthW σ θ v (D.graph σ θ (c,y)) :=
    (D.lengthW_continuous σ θ v).comp hX
  have hA : Continuous A := (continuous_finsetSum _ fun I _ =>
    ((D.spatialArray_smooth I).continuous.comp hX).pow 2).sqrt
  have h₁ (y : R₂) : ‖‖Sharp.Frame.components ((D.leaf σ θ c).e y) 0 1
      (capPlane (D.graph σ θ) c (D.compD σ θ v i) y)‖‖ ≤
        D.lengthW σ θ v (D.graph σ θ (c,y)) + K * A y := by
    rw [norm_norm,capPlane_norm]
    exact (D.compD_le σ θ v _ i (D.screen_normal σ θ c y) (D.screen_ortho σ θ c y)).trans
      (D.comp_slice_le σ θ v _ (D.bounded σ θ v hv _) i)
  have h₂ : eLpNorm (fun y : R₂ => D.lengthW σ θ v (D.graph σ θ (c,y))) 2 volume ≤
      ENNReal.ofReal (K*η) :=
    (le_self_add.trans le_self_add).trans (D.angular σ θ c v hv)
  have h₃ : eLpNorm A 2 volume ≤
      ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K*η)) := by
    have key := frame_trace (D.leafChart σ θ c) D.ortho D.spatialArray_smooth
      (D.norm_eq 2 D.spatialArray).symm.le (D.norm_eq 2 (D.d D.spatialArray)).symm.le
      (D.spatial.trans_lt ENNReal.ofReal_lt_top) c
    simp only [D.leafChart_point σ θ c] at key
    obtain ⟨hF,-,h⟩ := key
    rw [ENNReal.ofReal_mul (traceCost_nonneg _ (by positivity))]
    refine (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun y => ?_))).trans
      (h.trans (mul_le_mul_right D.spatial _))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
  refine (eLpNorm_mono_real h₁).trans ((eLpNorm_add_le ha.aestronglyMeasurable
    (hA.aestronglyMeasurable.const_mul K) (by norm_num)).trans ?_)
  have h₄ : eLpNorm (fun y => K * A y) 2 volume ≤ ENNReal.ofReal K *
      ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K*η)) := by
    refine (eLpNorm_const_smul_le (c := K) (f := A)).trans ?_
    rw [Real.enorm_of_nonneg hK]
    exact mul_le_mul_right h₃ _
  refine (add_le_add h₂ h₄).trans_eq ?_
  have ht₀ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  rw [← ENNReal.ofReal_mul hK,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [componentConstant]
  ring

end CapData
end Curvature.Optical.Alignment
