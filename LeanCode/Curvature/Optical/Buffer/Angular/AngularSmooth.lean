import Curvature.Optical.Buffer.Angular.HessianSlope

/-!
# Smoothness of the angular derivatives of the normal on the slab

For the Borel lengths of `st:fd115-1:normal-derivatives`. At a fixed angle the slice gradient of a
smooth function, the columns of `W = d_ωN` and `d_ωb` are smooth up to the caps. The screen part
`C_ab` of the second angular derivative of N is the projection of
`b⁻¹(p_aW_b+p_bW_a)-b∇(∇^σd_ωu)_ab`, so it is smooth too, and with it the arrays of `d_ωJ` and `J`
in the prepared frame.
-/

open Filter IsManifold Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Initial.CapArea (project)
open PhaseSlab (angularHess length₂ normalC normalE normalR planeBasis)
open Slab (side)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere}

local notation "Jt" => Time.Domain.closedInterval B.pos
set_option quotPrecheck false in
local notation "𝓜" => Icc 0 S ×ˢ (univ : Set Space)

theorem pair_smooth {Y Z : ℝ × Space → Space} (hY : ContDiffOn ℝ ∞ Y 𝓜)
    (hZ : ContDiffOn ℝ ∞ Z 𝓜) : ContDiffOn ℝ ∞ (fun q => B.slab.slice q (Y q) (Z q)) 𝓜 :=
  (B.slice_smooth.smooth.clm_apply hY).clm_apply hZ

/-- The slice gradient of a smooth function is smooth up to the caps. -/
theorem grad_contDiff {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f 𝓜) :
    ContDiffOn ℝ ∞ (fun q => B.slab.grad q f) 𝓜 := by
  have hu : UniqueDiffOn ℝ 𝓜 := side_unique Jt
  have h₁ : ContDiffOn ℝ ∞ (fun q => (B.slab.slice q).inverse) 𝓜 := fun q hq =>
    ((PhaseSlab.slice_invertible (D := B.slab) (p := q) hq.1).contDiffAt_map_inverse
      (n := ∞)).comp_contDiffWithinAt q (B.slice_smooth.smooth q hq)
  have h₂ : ContDiffOn ℝ ∞ (fun q => (diff Jt f q).comp (.inr ℝ ℝ Space)) 𝓜 :=
    (hf.fderivWithin hu (m := ∞) (by simp)).clm_comp contDiffOn_const
  exact (h₁.clm_apply h₂).congr fun q hq => PositivePhase.grad_diff (function_of_contDiff hf) hq.1

/-- `d_ωb[e]` is smooth up to the caps. -/
theorem db_contDiff (e : planeAt θ) : ContDiffOn ℝ ∞ (fun q => B.db q θ e) 𝓜 :=
  (function_contDiff ((PositivePhase.comp_bdot (P := B.phase) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle (mem_univ θ)) (direction θ e)).regular
      (PositivePhase.preferred_angle (mem_univ θ)))).congr fun q _ =>
        (angular_direction (B.phase.b q) θ e).symm

theorem normal_contDiff : ContDiffOn ℝ ∞ (fun q => B.N q θ) 𝓜 :=
  (vector_contDiff (smooth_N B.phase θ)).snd

/-- The columns of `W = d_ωN` are smooth up to the caps. -/
theorem dN_contDiff (e : planeAt θ) : ContDiffOn ℝ ∞ (fun q => B.dN q θ e) 𝓜 := by
  have h := (vector_contDiff ((PositivePhase.comp_W (P := B.phase) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle (mem_univ θ)) (direction θ e)).regular
      (PositivePhase.preferred_angle (mem_univ θ)))).snd
  refine h.congr fun q hq => ?_
  have h₁ : B.phase.W q θ (direction θ e) = ((0:ℝ),B.dN q θ e) :=
    (angular_direction _ θ e).trans (PhaseSlab.angularD_clm (ContinuousLinearMap.inr ℝ ℝ Space)
      (PhaseSlab.normal_smooth B.phase hq.1 (mem_univ θ)) e)
  exact (congrArg Prod.snd h₁).symm

/-- The field whose screen part is `C_ab`. -/
def screenField (θ : Sphere) (a c : planeAt θ) (q : ℝ × Space) : Space :=
  (B.b q θ)⁻¹ • (B.db q θ a • B.dN q θ c + B.db q θ c • B.dN q θ a) -
    B.b q θ • B.slab.grad q (angularHess B.phase θ a c)

theorem screenField_contDiff (a c : planeAt θ) : ContDiffOn ℝ ∞ (B.screenField θ a c) 𝓜 := by
  have hb := lapse_contDiff B.phase θ
  exact ((hb.inv fun q hq => (B.phase.b_pos hq.1 (mem_univ θ)).ne').smul
    (((B.db_contDiff a).smul (B.dN_contDiff c)).add
      ((B.db_contDiff c).smul (B.dN_contDiff a)))).sub
        (hb.smul (B.grad_contDiff (function_contDiff (PhaseSlab.smooth_hessian B.phase θ a c))))

/-- `C_ab = Π(b⁻¹(p_aW_b+p_bW_a)-b∇𝓗_ab)`. -/
theorem normalC_eq {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (a c : planeAt θ) :
    normalC B.phase q θ a c = B.screenField θ a c q -
      B.slab.slice q (B.screenField θ a c q) (B.N q θ) • B.N q θ := by
  have hs (v w : Space) : B.slab.slice q v w = B.slab.slice q w v :=
    (B.slab.riemannian q.1 hq).symm q.2 v w
  have hN : B.slab.slice q (B.N q θ) (B.N q θ) = 1 := PhaseSlab.normal_unit B.phase hq (mem_univ θ)
  have hC : B.slab.slice q (normalC B.phase q θ a c) (B.N q θ) = 0 :=
    PhaseSlab.normalC_normal B.phase hq a c
  have hb : B.b q θ ≠ 0 := (B.phase.b_pos hq (mem_univ θ)).ne'
  set Z := B.screenField θ a c q with hZ
  have key (V : Space) (hV : B.slab.slice q (B.N q θ) V = 0) :
      B.slab.slice q (normalC B.phase q θ a c) V = B.slab.slice q Z V := by
    have h₁ := PhaseSlab.hessian_screen B.phase hq a c hV
    rw [PhaseSlab.diff_slice (f := angularHess B.phase θ a c)
      (PhaseSlab.smooth_hessian B.phase θ a c) hq B.slab,
      ← B.slab.grad_pair hq (angularHess B.phase θ a c) V] at h₁
    rw [hZ,screenField]
    simp only [map_sub,map_add,map_smul,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul]
    change B.slab.slice q (B.slab.grad q (angularHess B.phase θ a c)) V =
      -((B.b q θ)⁻¹ * B.slab.slice q (normalC B.phase q θ a c) V) + (B.b q θ ^ 2)⁻¹ *
        (B.db q θ a * B.slab.slice q (B.dN q θ c) V + B.db q θ c * B.slab.slice q (B.dN q θ a) V)
      at h₁
    rw [h₁]
    field_simp
    ring
  set w := normalC B.phase q θ a c - (Z - B.slab.slice q Z (B.N q θ) • B.N q θ) with hw
  have h₀ : B.slab.slice q w w = 0 := by
    have h₂ : B.slab.slice q w (B.N q θ) = 0 := by
      simp only [hw,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,hC,hN]
      ring
    have h₃ : B.slab.slice q (B.N q θ) w = 0 := (hs _ _).trans h₂
    have h₄ (V : Space) : B.slab.slice q w V = B.slab.slice q (normalC B.phase q θ a c) V -
        (B.slab.slice q Z V - B.slab.slice q Z (B.N q θ) * B.slab.slice q (B.N q θ) V) := by
      simp only [hw,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
    rw [h₄,key w h₃,h₃,mul_zero,sub_zero,sub_self]
  by_contra hne
  exact (PhaseSlab.slice_pos B.slab hq (sub_ne_zero.mpr hne)).ne' h₀

theorem normalC_contDiff (a c : planeAt θ) :
    ContDiffOn ℝ ∞ (fun q => normalC B.phase q θ a c) 𝓜 :=
  ((B.screenField_contDiff a c).sub ((B.pair_smooth (B.screenField_contDiff a c)
    B.normal_contDiff).smul B.normal_contDiff)).congr fun _ hq => B.normalC_eq hq.1 a c

theorem normalR_contDiff (a c : planeAt θ) :
    ContDiffOn ℝ ∞ (fun q => normalR B.phase q θ a c) 𝓜 :=
  ((B.normalC_contDiff a c).sub (((B.pair_smooth (B.dN_contDiff a) (B.dN_contDiff c)).sub
    contDiffOn_const).smul B.normal_contDiff)).congr fun _ hq =>
      PhaseSlab.normalR_split B.phase hq.1 a c

/-- `|C_ab|` is continuous up to the caps. -/
theorem screen_continuous (a c : planeAt θ) :
    ContinuousOn (fun q => B.slab.length q (normalC B.phase q θ a c)) 𝓜 :=
  (B.pair_smooth (B.normalC_contDiff a c) (B.normalC_contDiff a c)).continuousOn.sqrt

/-- `|d_ωJ|` is continuous up to the caps. -/
theorem turnJ_continuous (θ : Sphere) : ContinuousOn (B.turnJ θ) 𝓜 := by
  have h : ContinuousOn (fun q => ∑ a, ∑ c, B.slab.slice q
      (normalR B.phase q θ (planeBasis θ a) (planeBasis θ c))
      (normalR B.phase q θ (planeBasis θ a) (planeBasis θ c))) 𝓜 :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun c _ =>
      (B.pair_smooth (B.normalR_contDiff _ _) (B.normalR_contDiff _ _)).continuousOn
  exact h.sqrt.congr fun q hq => B.turnJ_eq hq.1

/-- The columns of J are smooth up to the caps. -/
theorem normalColumn_contDiff (θ : Sphere) (k : Fin 3) :
    ContDiffOn ℝ ∞ (B.normalColumn θ k) 𝓜 := by
  have h : ContDiffOn ℝ ∞ (fun q => ⟪(θ : Space),EuclideanSpace.single k 1⟫ • B.N q θ) 𝓜 :=
    (B.normal_contDiff (θ := θ)).const_smul _
  exact ((B.dN_contDiff (project θ (EuclideanSpace.single k 1))).add h).congr fun q _ =>
    B.normalColumn_apply θ k q

theorem frame_contDiff (F : SliceFrame B.slab) (i : Fin 3) : ContDiffOn ℝ ∞ (F.E i) 𝓜 :=
  (vector_contDiff (F.smooth i)).snd

/-- The entries `g(Je_k,E_i)` are smooth up to the caps. -/
theorem frameEntry_contDiff (F : SliceFrame B.slab) (θ : Sphere) (i k : Fin 3) :
    ContDiffOn ℝ ∞ (B.frameEntry F θ i k) 𝓜 :=
  B.pair_smooth (B.normalColumn_contDiff θ k) (B.frame_contDiff F i)

/-- `|∇(J)_fr|` is continuous up to the caps. -/
theorem slopeJ_continuous (F : SliceFrame B.slab) (θ : Sphere) :
    ContinuousOn (B.slopeJ F θ) 𝓜 :=
  (continuousOn_finsetSum _ fun i _ => (B.pair_smooth
    (B.grad_contDiff (B.frameEntry_contDiff F θ i.1 i.2))
    (B.grad_contDiff (B.frameEntry_contDiff F θ i.1 i.2))).continuousOn).sqrt

end BufferSlab
end Curvature.Optical.Buffer
