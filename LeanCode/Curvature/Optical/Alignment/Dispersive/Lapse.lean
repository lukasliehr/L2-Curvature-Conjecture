import Curvature.Optical.Alignment.Face
import Curvature.Optical.Alignment.Gradients.SlabBound
import Curvature.Optical.Alignment.Shear.Matrix
import Curvature.Optical.ParallelFrame.Ray

/-!
# The null lapse of an alignment datum

The first part of Lemma `st:fd115-3:dispersive`. The optical chart bounds b by `K`. Along the rays
`∂_tb = -nbd`, the ray norm of d bounds its integral on every ray by continuity, and b is within
`Kη` of one on the first slice. The angular row bounds the operator norm of `d_ωb`. On a single
slice only the initial bound is used.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Parabolic (spatialDeriv)
open Sharp (time)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

/-- The constant of the null lapse and its angular derivative. -/
def lapseCost (K : ℝ) : ℝ := 2*K + K^2

/-- The norm of a list with one entry. -/
theorem scalar_list_norm (a : Sharp.Frame.ListSpace 0) : ‖a‖ = |a default| := by
  rw [EuclideanSpace.norm_eq,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _),Real.norm_eq_abs]
  exact congrArg (fun i => |a i|) (Subsingleton.elim _ _)

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-- Every point of the slab lies on the ray of its label on the face of its level. -/
theorem exists_label {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    ∃ y, D.X σ θ (D.T.v σ (t,x) θ) t y = x := by
  have h : x ∈ Set.range (D.X σ θ (D.T.v σ (t,x) θ) t) := by
    rw [((D.transported_face σ θ (D.T.v σ (t,x) θ)).2.2.1 t ht).2]
    rfl
  exact h

/-- In the optical chart the label vector `(1,0)` has length at most `K`, hence `b ≤ K`. -/
theorem null_lapse_le {q : Event} (hq : q.1 ∈ Icc 0 S) : D.T.b σ q θ ≤ K := by
  obtain ⟨t,x⟩ := q
  have ht : t ∈ Icc 0 S := hq
  let C := D.labels.angularChart σ θ
  have hx : C.X (t,C.inverse (t,x)) = x := C.slices.left t ht x
  let Y := spatialDeriv C.X (t,C.inverse (t,x)) (1,0)
  have h₁ : D.T.momentum σ (t,x) θ Y = 1 := by
    have h := C.momentum_deriv ht (C.inverse (t,x)) (1,0)
    rwa [hx] at h
  have h₂ : D.T.slab.slice (t,x) Y Y ≤ K^2 := by
    have h := (D.optical σ θ t ht (C.inverse (t,x)) (1,0)).2
    rw [C.metric_apply,hx] at h
    simpa using h
  have h₃ : D.T.slab.slice (t,x) (D.T.V σ (t,x) θ) Y = D.T.b σ (t,x) θ := by
    have h : D.T.slab.slice (t,x) (D.T.V σ (t,x) θ) Y =
        D.T.b σ (t,x) θ * D.T.slab.slice (t,x) (D.T.raised σ (t,x) θ) Y :=
      congrArg (fun a : Space →L[ℝ] ℝ => a Y) (map_smul (D.T.slab.slice (t,x)) _ _)
    rw [h,D.T.slice_pair_raised hq,h₁,mul_one]
  have h₄ := PhaseSlab.slice_nonneg (D := D.T.slab) hq (Y - D.T.b σ (t,x) θ • D.T.V σ (t,x) θ)
  have h₅ : D.T.slab.slice (t,x) Y (D.T.V σ (t,x) θ) = D.T.b σ (t,x) θ :=
    ((D.T.slab.riemannian t ht).symm x _ _).trans h₃
  have h₆ := D.T.V_unit hq (σ := σ) (θ := θ)
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,h₃,h₅,h₆] at h₄
  refine le_of_sq_le_sq ?_ (zero_le_one.trans D.one)
  nlinarith

theorem null_lapse_smooth : ContDiffOn ℝ ∞ (fun q => (D.T.phase σ).b q θ) (Lapse.slab S) :=
  Buffer.function_contDiff ((PositivePhase.comp_b (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle (mem_univ θ))).regular
      (PositivePhase.preferred_angle (mem_univ θ)))

/-- The velocity of the rays is `nL`. -/
theorem ray_velocity {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    HasDerivWithinAt (fun r => (D.chart σ θ).face c (r,y))
      (D.T.slab.n ((D.chart σ θ).face c (t,y)) •
        (D.T.phase σ).L ((D.chart σ θ).face c (t,y)) θ) (Icc 0 S) t := by
  have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ y⟩
  have hl : HasDerivWithinAt (fun r : ℝ => ((r,y) : ℝ × R₂)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  rw [← face_tangent_time (D.chart σ θ) c hz]
  exact ((face_smooth (D.chart σ θ) c (t,y) hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t hl (time_line y)

/-- The derivative `-nbd` of the null lapse along the rays. -/
def lapseSpeed (z : ℝ × R₂) : ℝ := -(D.T.slab.n ((D.chart σ θ).face c z) *
  ((D.T.phase σ).b ((D.chart σ θ).face c z) θ * ((D.T.phase σ).jet ((D.chart σ θ).face c z) θ).d))

/-- The equation `Lb = -bd` in the graph labels. -/
theorem lapse_ray {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    HasDerivWithinAt (fun r => (D.T.phase σ).b ((D.chart σ θ).face c (r,y)) θ)
      (D.lapseSpeed σ θ c (t,y)) (Icc 0 S) t := by
  have hd := ((D.null_lapse_smooth σ θ ((D.chart σ θ).face c (t,y))
    ⟨ht,mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun r => (D.chart σ θ).face c (r,y)) (Icc 0 S) (Lapse.slab S) :=
    fun r hr => ⟨hr,mem_univ _⟩
  refine (hd.comp_hasDerivWithinAt t (D.ray_velocity σ θ c ht y) hm).congr_deriv ?_
  rw [map_smul,smul_eq_mul,lapseSpeed,← mul_neg]
  exact congrArg _ (Buffer.outgoing_lapse (D.T.phase σ) θ
    (p := (D.chart σ θ).face c (t,y)) ht)

theorem defect_continuous : ContinuousOn
    (fun z => ((D.T.phase σ).jet ((D.chart σ θ).face c z) θ).d) 𝓧 := by
  have h := ((D.planar σ θ c).list_smooth (defect_tensor D.T σ θ)).continuousOn
  refine ((EuclideanSpace.proj (𝕜 := ℝ) (default : Sharp.Frame.Word 0)).continuous.comp_continuousOn
    h).congr fun z _ => ?_
  exact ((D.planar σ θ c).list_defect z).symm

/-- The ray norm of d bounds the integral of `|d|` on every ray. -/
theorem defect_ray (y : R₂) :
    ∫ t, |((D.T.phase σ).jet ((D.chart σ θ).face c (t,y)) θ).d| ∂time S ≤ K*η := by
  refine ParallelFrame.ray_le ⟨D.T.pos,D.T.le_one⟩
    (mul_nonneg (zero_le_one.trans D.one) D.range.1) (D.defect_continuous σ θ c).abs ?_ y
  refine le_of_eq_of_le ?_ (D.rows σ θ c).2.2.2.2.2.2
  rw [← (D.planar σ θ c).list_ray]
  refine congrArg (fun k => eLpNorm k ⊤ volume) (funext fun y => eLpNorm_congr_norm_ae
    (.of_forall fun t => ?_))
  exact (norm_abs_eq_norm _).trans ((congrArg abs ((D.planar σ θ c).list_defect (t,y))).symm.trans
    (scalar_list_norm _).symm)

theorem lapseSpeed_continuous : ContinuousOn (D.lapseSpeed σ θ c) 𝓧 := by
  have hm : MapsTo ((D.chart σ θ).face c) 𝓧 (Lapse.slab S) := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hf := (face_smooth (D.chart σ θ) c).continuousOn
  exact (((slab_lapse_smooth D.T).smooth.continuousOn.comp hf hm).mul
    (((D.null_lapse_smooth σ θ).continuousOn.comp hf hm).mul (D.defect_continuous σ θ c))).neg

/-- The null lapse is within `(K+K²)η` of one on the closed slab. -/
theorem null_lapse_bound {q : Event} (hq : q.1 ∈ Icc 0 S) :
    |D.T.b σ q θ - 1| ≤ (K+K^2)*η := by
  obtain ⟨t,x⟩ := q
  have ht : t ∈ Icc 0 S := hq
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have h₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,D.T.pos.le⟩
  let c := D.T.v σ (t,x) θ
  obtain ⟨y,hy⟩ := D.exists_label σ θ ht x
  have hl {f : ℝ × R₂ → ℝ} (hf : ContinuousOn f 𝓧) : ContinuousOn (fun r => f (r,y)) (Icc 0 S) :=
    hf.comp (f := fun r : ℝ => (r,y)) (continuousOn_id.prodMk continuousOn_const) (time_line y)
  have h := ParallelFrame.increment ht hK (hl (D.defect_continuous σ θ c).abs)
    (fun r _ => abs_nonneg _) (fun r hr => D.lapse_ray σ θ c hr y)
      (hl (D.lapseSpeed_continuous σ θ c)) fun r hr => by
        have hr' : ((D.chart σ θ).face c (r,y)).1 ∈ Icc 0 S := hr
        have hn : D.T.slab.n ((D.chart σ θ).face c (r,y)) ∈ Icc (1/2:ℝ) 1 :=
          D.lapse _ ⟨hr,mem_univ _⟩
        rw [lapseSpeed,norm_neg,Real.norm_eq_abs,abs_mul,abs_mul,D.T.phase_b hr',
          abs_of_nonneg (by linarith [hn.1]),abs_of_pos (D.T.b_pos hr')]
        refine (mul_le_of_le_one_left (by have := D.T.b_pos hr' (σ := σ) (θ := θ); positivity)
          hn.2).trans ?_
        exact mul_le_mul_of_nonneg_right (D.null_lapse_le σ θ hr') (abs_nonneg _)
  have h₁ : |D.T.b σ (t,x) θ - D.T.b σ (0,D.X σ θ c 0 y) θ| ≤ K * (K*η) := by
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (D.defect_ray σ θ c y) hK))
    have e₁ : (D.T.phase σ).b ((D.chart σ θ).face c (t,y)) θ = D.T.b σ (t,x) θ :=
      (D.T.phase_b (p := (D.chart σ θ).face c (t,y)) ht).trans
        (congrArg (fun x => D.T.b σ (t,x) θ) hy)
    rw [Real.norm_eq_abs,e₁]
    exact congrArg (fun a => |D.T.b σ (t,x) θ - a|)
      (D.T.phase_b (p := (D.chart σ θ).face c (0,y)) h₀).symm
  have h₂ : |D.T.b σ (0,D.X σ θ c 0 y) θ - 1| ≤ K*η :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (D.cap_normal σ θ (D.X σ θ c 0 y))
  have h₃ := abs_sub_le (D.T.b σ (t,x) θ) (D.T.b σ (0,D.X σ θ c 0 y) θ) 1
  nlinarith

/-- The operator norm of the angular derivative of the null lapse. -/
theorem lapse_angle_bound {q : Event} (hq : q.1 ∈ Icc 0 S) :
    ‖angularD (D.T.b σ q) θ‖ ≤ K*η := by
  obtain ⟨t,x⟩ := q
  have ht : t ∈ Icc 0 S := hq
  have hη : 0 ≤ K*η := mul_nonneg (zero_le_one.trans D.one) D.range.1
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hη fun v hv => ?_
  obtain ⟨y,hy⟩ := D.exists_label σ θ ht x
  have h := (le_add_self.trans (D.angular σ θ (D.T.v σ (t,x) θ) v hv))
  have h₁ := (le_iSup₂ (f := fun (q : ℝ × R₂) (_ : q ∈ 𝓧) => ENNReal.ofReal
    |D.lapseRate σ θ v ((D.chart σ θ).face (D.T.v σ (t,x) θ) q)|) (t,y) ⟨ht,mem_univ y⟩).trans h
  have h₂ : (D.chart σ θ).face (D.T.v σ (t,x) θ) (t,y) = (t,x) := congrArg (Prod.mk t) hy
  rw [ENNReal.ofReal_le_ofReal_iff hη,h₂] at h₁
  exact h₁

theorem lapse_sum {q : Event} (hq : q.1 ∈ Icc 0 S) :
    |D.T.b σ q θ - 1| + ‖angularD (D.T.b σ q) θ‖ ≤ lapseCost K * η := by
  have h₁ := D.null_lapse_bound σ θ hq
  have h₂ := D.lapse_angle_bound σ θ hq
  rw [lapseCost]
  linarith

end SlabData

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (x : Space)

theorem exists_label : ∃ y, D.graph σ θ (D.v σ (x,θ),y) = x := by
  have h : x ∈ Set.range (fun y => D.graph σ θ (D.v σ (x,θ),y)) := by
    rw [(D.initial_face σ θ (D.v σ (x,θ))).2.2.1]
    rfl
  exact h

theorem lapse_angle_bound : ‖angularD (fun ν => D.b σ ν x) θ‖ ≤ K*η := by
  have hη : 0 ≤ K*η := mul_nonneg (zero_le_one.trans D.one) D.range.1
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hη fun v hv => ?_
  obtain ⟨y,hy⟩ := D.exists_label σ θ x
  have h := (le_add_self.trans (D.angular σ θ (D.v σ (x,θ)) v hv))
  have h₁ := (le_iSup (fun y : R₂ => ENNReal.ofReal
    |D.lapseRate σ θ v (D.graph σ θ (D.v σ (x,θ),y))|) y).trans h
  rw [ENNReal.ofReal_le_ofReal_iff hη,hy] at h₁
  exact h₁

theorem lapse_sum : |D.b σ θ x - 1| + ‖angularD (fun ν => D.b σ ν x) θ‖ ≤ lapseCost K * η := by
  have h₁ : |D.b σ θ x - 1| ≤ K*η :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (D.cap_normal σ θ x)
  have h₂ := D.lapse_angle_bound σ θ x
  have h₃ : 0 ≤ K^2*η := mul_nonneg (sq_nonneg _) D.range.1
  rw [lapseCost]
  linarith

end CapData
end Curvature.Optical.Alignment
