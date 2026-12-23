import Curvature.Optical.FixedFace.Ordinary.Slab
import Curvature.Optical.Lapse.Leaf.Norms
import Curvature.Optical.PhaseSlab.Signed

/-!
# The signed optical data of the phase over the open slab

Definition `st:fd109-2:ordinary-data`. Over the open time interior the phase U is normal optical
data in the sense of `st:fm098-1:normal-optical-data`, since the provisional metric is a maximal
vacuum metric and `TU = -|∇U| < 0`. Its null lapse, frame and projector are the ones of the slab.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (NormalSlab)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Projection
open scoped NormalFoliation

local notation "𝓢" => 𝓘(ℝ,ChartSpace)
local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η}

/-! ## Smooth fields of the slab on the normal product -/

section Smooth

variable (B)

theorem smoothFunction_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) : SmoothFunction B.times ChartSpace f := fun χ hχ => by
  have h := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ)).contDiffOn fun z (hz : z ∈ region B.times χ) => hz.2.2
  exact hf.comp (contDiff_fst.contDiffOn.prodMk h) fun z hz => ⟨hz.1.1,mem_univ _⟩

theorem smoothVector_of {Y : ChartPoint → ChartPoint} (hY : ContDiffOn ℝ ∞ Y (Lapse.slab S)) :
    SmoothVector B.times Y := fun χ hχ => by
  have hs := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ)).contDiffOn fun z (hz : z ∈ region B.times χ) => hz.2.2
  have hd := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hχ)).fderiv_of_isOpen
    (m := ∞) χ.open_source (by simp)
  have h := smoothFunction_of B hY χ hχ
  refine h.fst.prodMk ?_
  refine ((hd.comp hs fun z hz => χ.map_target hz.2.2).clm_apply h.snd).congr fun z _ => ?_
  change (mfderiv 𝓢 𝓢 χ (χ.symm z.2)) (Y (z.1,χ.symm z.2)).2 = _
  rw [mfderiv_eq_fderiv]
  rfl

theorem diff_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ChartPoint → F)
    (p : ChartPoint) : diff B.times f p = fderivWithin ℝ f (Lapse.slab S) p := rfl

end Smooth

/-- The open time interior of the slab. -/
abbrev Interior (B : Lapse.Data S Λ η) := times B.times × ChartSpace

theorem slabPoint_mem (q : Interior B) : slabPoint q ∈ Lapse.slab S :=
  ⟨interior_subset (slabPoint_interior q),mem_univ _⟩

/-- The differential on the open product is the one of the slab. -/
theorem interior_diff {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S))
    (q : Interior B) (Y : ChartPoint) :
    mvfderiv 𝓐 (fun q : Interior B => f (slabPoint q)) q Y =
      fderivWithin ℝ f (Lapse.slab S) (slabPoint q) Y :=
  open_diff (smoothFunction_of B hf) q Y

/-- The connection of the open product is the one of the slab. -/
theorem interior_derivative {Z : TangentField (ℝ × ChartSpace) (Interior B)}
    {Y : ChartPoint → ChartPoint} (hY : ContDiffOn ℝ ∞ Y (Lapse.slab S))
    (h : ∀ q, Z q = Y (slabPoint q)) (q : Interior B) (W : ChartPoint) :
    B.product.ambient.smooth.vectorDerivative Z q W = B.derivative Y (slabPoint q) W := by
  rw [show Z = openField Y from funext h]
  exact (open_derivative B.product (smoothVector_of B hY) q W).trans
    (DFunLike.congr_fun (B.product_cov _ _) W)

theorem interior_metric (q : Interior B) (Y Z : ChartPoint) :
    B.product.ambient.metric q Y Z = B.metric (slabPoint q) Y Z := B.product.ambient_metric q Y Z

theorem interior_T (q : Interior B) : B.product.ambient.T q = B.T (slabPoint q) :=
  B.product.ambient_T q

namespace Charts

variable (C : Charts B K) {p : ChartPoint}

/-- The generator L is dual to `b dU`. -/
theorem L_pair (hp : p ∈ Lapse.slab S) (Y : ChartPoint) :
    B.metric p (L B C.U p) Y = b B C.U p * C.dU p Y := by
  have hY : Y = (B.n p * Y.1) • B.T p + (0,Y.2) := by
    refine Prod.ext ?_ ?_
    · simp only [Lapse.Fields.T,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,add_zero]
      rw [mul_right_comm,mul_inv_cancel₀ (B.n_pos hp).ne',one_mul]
    · simp [Lapse.Fields.T]
  have hT : C.dU p (B.T p) = -(b B C.U p)⁻¹ := (C.optical p hp).trans (by rw [b,inv_inv])
  have hb := (C.b_pos hp).ne'
  rw [L,map_add,add_apply,T_pair]
  have hs : B.metric p (0,V B C.U p) Y = b B C.U p * C.dU p (0,Y.2) := by
    rw [← C.V_pair hp]
    simp [Lapse.Fields.metric_apply]
  rw [hs]
  conv_rhs => rw [hY,map_add,map_smul,hT,smul_eq_mul]
  field_simp

theorem L_null (hp : p ∈ Lapse.slab S) : B.metric p (L B C.U p) (L B C.U p) = 0 := by
  simp only [L,map_add,add_apply,T_unit hp,T_slice,slice_T,slice_metric,C.V_unit hp]
  norm_num

/-- The signed optical data of the phase U over the open time interior. -/
def signed : Negative B.product.ambient (univ : Set (Interior B)) where
  dimension := B.product.dimension
  vacuum := B.product_vacuum
  maximal := PhaseSlab.ambient_maximal B.product_maximal
  isOpen := isOpen_univ
  U := fun q => C.U (slabPoint q)
  smooth := (open_smooth (smoothFunction_of B C.smooth_U.smooth)).contMDiffOn
  null q _ := by
    have hp := slabPoint_mem q
    have hg : gradient 𝓐 B.product.ambient.metric (fun q : Interior B => C.U (slabPoint q)) q =
        (b B C.U (slabPoint q))⁻¹ • L B C.U (slabPoint q) := by
      refine (B.metric_invertible hp).injective (ContinuousLinearMap.ext fun Y => ?_)
      refine ((interior_metric q _ Y).symm.trans
        (B.product.ambient.smooth.gradient_pairing _ q Y)).trans ?_
      rw [interior_diff C.smooth_U.smooth,map_smul,smul_apply,C.L_pair hp,smul_eq_mul,
        inv_mul_cancel_left₀ (C.b_pos hp).ne']
      rfl
    rw [hg]
    refine (interior_metric q _ _).trans ?_
    rw [map_smul,map_smul,smul_apply,C.L_null hp,smul_zero,smul_zero]
  negative q _ := by
    rw [act,interior_T,interior_diff C.smooth_U.smooth]
    exact C.negative _ (slabPoint_mem q)

/-! ## The frame of the signed data -/

section Frame

variable (q : Interior B)

theorem signed_b : C.signed.b q = b B C.U (slabPoint q) := by
  rw [C.signed.b_eq]
  have h : act B.product.ambient.T C.signed.U q = B.dT C.U (slabPoint q) := by
    rw [act,interior_T]
    exact interior_diff C.smooth_U.smooth q _
  rw [h,C.optical _ (slabPoint_mem q),inv_neg,neg_neg]
  rfl

theorem signed_gradU : C.signed.gradU q = grad B C.U (slabPoint q) := by
  refine (metric_invertible (B := B) (slabPoint_mem q)).injective
    (ContinuousLinearMap.ext fun Y => ?_)
  have h := (B.product.ambient.riemannian q.1 q.1.property).toSmoothMetric.gradient_pairing
    (fun x => C.U (q.1,x)) q.2 Y
  refine h.trans ?_
  rw [grad,(metric_invertible (B := B) (slabPoint_mem q)).self_apply_inverse,mvfderiv,
    mfderiv_eq_fderiv]
  rfl

theorem signed_V : C.signed.V q = (0,V B C.U (slabPoint q)) := by
  rw [C.signed.V_eq (mem_univ q),signed_b,signed_gradU]
  rfl

theorem signed_L : C.signed.L q = L B C.U (slabPoint q) :=
  congrArg₂ (fun Y Z : ChartPoint => Y + Z) (interior_T q) (C.signed_V q)

theorem signed_B : C.signed.B q = Lbar B C.U (slabPoint q) :=
  congrArg₂ (fun Y Z : ChartPoint => Y - Z) (interior_T q) (C.signed_V q)

/-- The projector of the signed data is the screen projection of the spatial part. -/
theorem signed_proj (Y : ChartPoint) : (C.signed.screen.fibre q).proj Y =
    ((0,orth (B.g (slabPoint q)) (V B C.U (slabPoint q)) Y.2) : ChartPoint) := by
  have hp := slabPoint_mem q
  have hT : B.product.ambient.metric q (B.product.ambient.T q) Y =
      -(B.n (slabPoint q) * Y.1) := by
    rw [interior_metric,interior_T,T_pair]
  have hV : B.product.ambient.metric q (C.signed.V q) Y =
      B.g (slabPoint q) (V B C.U (slabPoint q)) Y.2 := by
    rw [interior_metric,signed_V]
    simp [Lapse.Fields.metric_apply]
  refine (congrArg₂ (fun Z W : ChartPoint => Y + Z - W)
    (congrArg₂ (fun (c : ℝ) (Z : ChartPoint) => c • Z) hT (interior_T q))
    (congrArg₂ (fun (c : ℝ) (Z : ChartPoint) => c • Z) hV (C.signed_V q))).trans ?_
  refine Prod.ext ?_ ?_
  · change Y.1 + -(B.n (slabPoint q) * Y.1) * (B.n (slabPoint q))⁻¹ -
      B.g (slabPoint q) (V B C.U (slabPoint q)) Y.2 * 0 = 0
    rw [neg_mul,mul_right_comm,mul_inv_cancel₀ (B.n_pos hp).ne']
    ring
  · change Y.2 + -(B.n (slabPoint q) * Y.1) • (0 : ChartSpace) - _ = _
    rw [smul_zero,add_zero]
    rfl

/-- The screen of the signed data consists of the slice vectors orthogonal to V. -/
theorem signed_screen (Y : ChartPoint) : Y ∈ (C.signed.screen.fibre q).plane ↔
    Y.1 = 0 ∧ B.g (slabPoint q) (V B C.U (slabPoint q)) Y.2 = 0 := by
  have hp := slabPoint_mem q
  constructor
  · intro h
    have h1 := (C.signed.screen.fibre q).proj_eq h
    rw [signed_proj] at h1
    refine ⟨(congrArg Prod.fst h1).symm,?_⟩
    have h2 : orth (B.g (slabPoint q)) (V B C.U (slabPoint q)) Y.2 = Y.2 := congrArg Prod.snd h1
    rw [← h2,orth_apply,map_sub,map_smul,C.V_unit hp,smul_eq_mul,mul_one,sub_self]
  · rintro ⟨h1,h2⟩
    have h : (C.signed.screen.fibre q).proj Y = Y := by
      rw [signed_proj,orth_apply,h2,zero_smul,sub_zero]
      exact Prod.ext h1.symm rfl
    rw [← h]
    exact (C.signed.screen.validAt (mem_univ q)).proj_mem _

end Frame

end Charts
end Curvature.Optical.FixedFace
