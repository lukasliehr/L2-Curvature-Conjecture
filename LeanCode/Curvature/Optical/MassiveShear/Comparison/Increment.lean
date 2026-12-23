import Curvature.Optical.MassiveShear.Comparison.Angular
import Curvature.Optical.MassiveShear.Comparison.Arc
import Curvature.Optical.MassiveShear.Comparison.Components
import Curvature.Optical.PhaseSlab.RoundHessian

/-!
# The angular increment of the localized remainder

For Theorem `st:a19-shear-sector:comparison`. In the angle-independent frame of the buffer the full
angular derivative of `Y°` in a unit direction is at most `|D_ωY| + 4K|Y|`. So its norms in `L²`,
`L⁶` and `L⁴` on every face are at most `(1+4K)C₀η`, and the volume norms follow since the cutoff
does not depend on the angle. The increment is the integral of this derivative along a short arc.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space planeAt)
open AngularGeometry (direction)
open Buffer (BufferSlab Step)
open Dispersive (angularD)
open PhaseSlab (face slabVolume)
open Sharp (X)

/-- The angular derivative commutes with multiplication by a number. -/
theorem Comparison.angularD_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Sphere → F} {θ : Sphere} (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (c : ℝ)
    (ϑ : planeAt θ) : angularD (fun ν => c • f ν) θ ϑ = c • angularD f θ ϑ :=
  PhaseSlab.angularD_clm (c • ContinuousLinearMap.id ℝ F) hf ϑ

/-- The triangle inequality for the norms on a face. -/
theorem Face.bulk_combine {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)
    {a b : ℝ × Space → ℝ} (ha : ContinuousOn (a ∘ F.Φ) (ClosedData.cylinder 0 S X))
    (hb : ContinuousOn (b ∘ F.Φ) (ClosedData.cylinder 0 S X)) {c : ℝ} (hc : 0 ≤ c) {q : ℝ≥0∞}
    (hq : 1 ≤ q) : F.bulk q (fun p => a p + c * b p) ≤
      F.bulk q a + ENNReal.ofReal c * F.bulk q b := by
  have hm {f : ℝ × X → ℝ} (hf : ContinuousOn f (ClosedData.cylinder 0 S X)) :
      AEStronglyMeasurable f (CutTrace.areaSlab F.setting) := by
    refine AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) ?_
    rw [Sharp.slab_closed]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod .univ)
  refine (eLpNorm_add_le (hm ha) ((hm hb).const_mul c) hq).trans (add_le_add le_rfl ?_)
  refine (eLpNorm_const_smul c (b ∘ F.Φ) q _).trans_le ?_
  rw [Real.enorm_of_nonneg hc]
  exact le_rfl

section Residual

variable {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles)

/-- The constant of `st:fd116-2:angular-gradient`. -/
def residualCost : ℝ := (angular_gradient T prof).choose

theorem residualCost_pos : 0 < residualCost T prof := (angular_gradient T prof).choose_spec.1

variable {T prof} {S h η : ℝ} {D : Prepared K T prof S h η}
    {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The residual and its projected derivative on a face. -/
theorem Prepared.Split.residual_faces (H : D.Split U Z) (v : ℝ) {θ : Sphere} {ϑ : planeAt θ}
    (hϑ : ‖ϑ‖ = 1) :
    (ContinuousOn (D.mag θ (fun p => D.residual U p θ) ∘ (D.face v θ).Φ)
        (ClosedData.cylinder 0 S X) ∧ ∀ q : ℝ≥0∞, q = 2 ∨ q = 6 →
      (D.face v θ).bulk q (D.mag θ fun p => D.residual U p θ) ≤
        ENNReal.ofReal (residualCost T prof * η)) ∧
    (ContinuousOn (D.mag θ (D.residualD U ϑ) ∘ (D.face v θ).Φ)
        (ClosedData.cylinder 0 S X) ∧ ∀ q : ℝ≥0∞, q = 2 ∨ q = 6 →
      (D.face v θ).bulk q (D.mag θ (D.residualD U ϑ)) ≤
        ENNReal.ofReal (residualCost T prof * η)) := by
  have h := (angular_gradient T prof).choose_spec.2 D H v θ ϑ hϑ
  have h₁ := h _ (mem_insert _ _)
  have h₂ := h _ (mem_insert_of_mem _ rfl)
  refine ⟨⟨h₁.1,fun q hq => ?_⟩,h₂.1,fun q hq => ?_⟩
  · rcases hq with rfl | rfl
    · exact le_self_add.trans h₁.2
    · exact le_add_self.trans h₁.2
  · rcases hq with rfl | rfl
    · exact le_self_add.trans h₂.2
    · exact le_add_self.trans h₂.2

/-- The angular velocity of the normal is at most `K` at every point of the slab. -/
theorem Prepared.speed_slab (D : Prepared K T prof S h η) {θ : Sphere} {ϑ : planeAt θ}
    (hϑ : ‖ϑ‖ = 1) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) : D.speed ϑ p ≤ K := by
  obtain ⟨y,hy⟩ := D.exists_label hp θ
  have h := (D.face (D.phase.u (p.1,p.2,θ)) θ).speed_le (D.bounds _ θ) hϑ (z := (p.1,y))
    ⟨hp,mem_univ _⟩
  rwa [hy] at h

end Residual

namespace Localized

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Step}
    {S h η Λ A I₀ C R Cₑ : ℝ} (L : Localized T prof φ S h η Λ A I₀ C R Cₑ)

/-- The components of `Y°` in the spatial frame, extended by zero. -/
def restArray (θ : Sphere) : ℝ × Space → EuclideanSpace ℝ (Fin 2 → Fin 3) :=
  (closedSlab S).indicator fun p => componentMap L.frame p (L.rest p θ)

theorem restArray_measurable (θ : Sphere) : Measurable (L.restArray θ) :=
  slab_measurable_indicator (componentMap_continuousOn L.frame
    (L.fields_patch.2.angle_continuousOn L.pos θ))

theorem restArray_inside {p : ℝ × Space} (hp : p ∈ closedSlab S) : (fun θ => L.restArray θ p) =
    fun θ => componentMap L.frame p (L.rest p θ) := funext fun _ => indicator_of_mem hp _

theorem restArray_outside {p : ℝ × Space} (hp : p ∉ closedSlab S) :
    (fun θ => L.restArray θ p) = fun _ => 0 := funext fun _ => indicator_of_notMem hp _

/-- At every point the components are smooth in the angle. -/
theorem restArray_smooth (p : ℝ × Space) :
    ContMDiff (𝓡 2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2 → Fin 3)) ∞ fun θ => L.restArray θ p := by
  by_cases hp : p ∈ closedSlab S
  · rw [L.restArray_inside hp]
    exact (componentMap L.frame p).contDiff.contMDiff.comp
      (L.fields_patch.2.contMDiff L.pos hp.1)
  · rw [L.restArray_outside hp]
    exact contMDiff_const

/-- The angular derivative of the components. -/
theorem restArray_deriv {θ : Sphere} (ϑ : planeAt θ) :
    (fun p => angularD (fun ν => L.restArray ν p) θ ϑ) = (closedSlab S).indicator fun p =>
      componentMap L.frame p (AngularGeometry.angular X (L.rest p) θ (direction θ ϑ)) := by
  funext p
  by_cases hp : p ∈ closedSlab S
  · rw [indicator_of_mem hp,L.restArray_inside hp,PhaseSlab.angularD_clm _
      (L.fields_patch.2.contMDiff L.pos hp.1 θ),AngularGeometry.angular_direction]
  · rw [indicator_of_notMem hp,L.restArray_outside hp,← AngularGeometry.angular_direction,
      AngularGeometry.angular,mfderiv_const]
    rfl

/-- The length of the angular derivative of `Y°` at a point of the slab. -/
theorem deriv_length {θ : Sphere} {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) :
    spatialLength L.frame p (AngularGeometry.angular X (L.rest p) θ (direction θ ϑ)) ≤
      L.mag θ (L.residualD L.U ϑ) p + 4*K * L.mag θ (fun p => L.residual L.U p θ) p := by
  obtain ⟨t,x⟩ := p
  obtain ⟨h₀,h₁⟩ := L.cut_mem x
  have h₂ := Comparison.angular_length (L.split.residual_field ⟨t,hp⟩) (p := (t,x)) hp θ L.frame ϑ
  rw [L.split.residual_value ⟨t,hp⟩ x] at h₂
  have h₃ : AngularGeometry.angular X (L.rest (t,x)) θ (direction θ ϑ) =
      L.buffer.ι x • AngularGeometry.angular X (L.residual L.U (t,x)) θ (direction θ ϑ) := by
    rw [AngularGeometry.angular_direction,AngularGeometry.angular_direction]
    exact Comparison.angularD_smul (L.shear_patch.2.contMDiff L.pos (p := (t,x)) hp θ) _ ϑ
  have h₄ := L.speed_slab hϑ (p := (t,x)) hp
  have h₅ : 0 ≤ L.phase.size (t,x) θ (L.residual L.U (t,x) θ) := L.phase.size_nonneg _
  have h₆ : spatialLength L.frame (t,x) (L.buffer.ι x •
      AngularGeometry.angular X (L.residual L.U (t,x)) θ (direction θ ϑ)) =
        |L.buffer.ι x| * spatialLength L.frame (t,x)
          (AngularGeometry.angular X (L.residual L.U (t,x)) θ (direction θ ϑ)) :=
    AngularGeometry.frameLength_smul _ _
  rw [h₃,h₆,abs_of_nonneg h₀]
  refine (mul_le_of_le_one_left (AngularGeometry.frameLength_nonneg _ _) h₁).trans (h₂.trans ?_)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ h₅)
  push_cast
  linarith

/-- The components vanish outside of the support of the cutoff, at every angle. -/
theorem restArray_far {p : ℝ × Space} (hx : 2*R ≤ ‖p.2‖) :
    (fun θ => L.restArray θ p) = fun _ => 0 := by
  by_cases hp : p ∈ closedSlab S
  · rw [L.restArray_inside hp]
    exact funext fun θ => by rw [(outside (L := L) hx).2,map_zero]
  · exact L.restArray_outside hp

theorem deriv_measurable {θ : Sphere} (ϑ : planeAt θ) :
    Measurable fun p => angularD (fun ν => L.restArray ν p) θ ϑ := by
  rw [L.restArray_deriv ϑ]
  exact slab_measurable_indicator (componentMap_continuousOn L.frame
    (L.fields_patch.2.angular_continuousOn L.pos θ _))

variable (hK : 0 ≤ K)
include hK

/-- The norms of the full angular derivative on the faces. -/
theorem deriv_face {θ : Sphere} {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1) (v : ℝ) {q : ℝ≥0∞}
    (hq : q = 4 ∨ q = 6) :
    eLpNorm (fun p => ‖angularD (fun ν => L.restArray ν p) θ ϑ‖) q (face L.phase v θ) ≤
      ENNReal.ofReal ((1+4*K)*residualCost T prof*η) := by
  obtain ⟨⟨c₁,b₁⟩,c₂,b₂⟩ := L.split.residual_faces v hϑ
  have hη := L.size.1
  have hC := (residualCost_pos T prof).le
  have h (q : ℝ≥0∞) (h₁ : 1 ≤ q) (hq : q = 2 ∨ q = 6) :
      eLpNorm (fun p => ‖angularD (fun ν => L.restArray ν p) θ ϑ‖) q (face L.phase v θ) ≤
        ENNReal.ofReal ((1+4*K)*residualCost T prof*η) := by
    have h₂ : eLpNorm (fun p => ‖angularD (fun ν => L.restArray ν p) θ ϑ‖) q
        (face L.phase v θ) ≤ eLpNorm (fun p => L.mag θ (L.residualD L.U ϑ) p +
          4*K * L.mag θ (fun p => L.residual L.U p θ) p) q (face L.phase v θ) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [L.comparison.base.face_mem v θ] with p hp
      rw [norm_norm,congrFun (L.restArray_deriv ϑ) p,
        indicator_of_mem (show p ∈ closedSlab S from ⟨hp.1,mem_univ _⟩)]
      exact ((componentMap_norm _ _ _).trans_le (L.deriv_length hϑ hp.1)).trans (le_abs_self _)
    refine h₂.trans (((L.face v θ).bulk_eq L.coordinates q _).ge.trans ?_)
    refine ((L.face v θ).bulk_combine c₂ c₁ (by positivity) h₁).trans ?_
    refine (add_le_add (b₂ q hq) (mul_le_mul_right (b₁ q hq) _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rcases hq with rfl | rfl
  · exact Comparison.four_le (L.deriv_measurable ϑ).norm (h 2 (by norm_num) (.inl rfl))
      (h 6 (by norm_num) (.inr rfl))
  · exact h 6 (by norm_num) (.inr rfl)

/-- The volume norms of the full angular derivative. -/
theorem deriv_volume {θ : Sphere} {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1) {q : ℝ≥0∞}
    (hq : q = 4 ∨ q = 6) :
    eLpNorm (fun p => angularD (fun ν => L.restArray ν p) θ ϑ) q (slabVolume L.slab) ≤
      ENNReal.ofReal (volumeCost A (BufferSlab.phaseConst A Λ I₀ (3*R)) q *
        ((1+4*K)*residualCost T prof*η)) := by
  have h := L.volume_norm θ (L.deriv_measurable ϑ).norm (fun p _ hx => ?_)
    (by rcases hq with rfl | rfl <;> norm_num) (by rcases hq with rfl | rfl <;> norm_num)
    fun v => L.deriv_face hK hϑ v hq
  · rwa [eLpNorm_norm] at h
  · rw [L.restArray_far hx,← AngularGeometry.angular_direction,AngularGeometry.angular,
      mfderiv_const]
    exact norm_zero

/-- The increment of the localized remainder between two angles. -/
theorem rest_increment {I : Set ℝ} {q : ℝ≥0∞} (hq : q = 4 ∨ q = 6) (α ν : Sphere) :
    L.bulk I q (fun p => L.rest p α - L.rest p ν) ≤
      ENNReal.ofReal (Real.pi/2 * volumeCost A (BufferSlab.phaseConst A Λ I₀ (3*R)) q *
        ((1+4*K)*residualCost T prof) * η * ‖(α : Space) - ν‖) := by
  have h₁ : ((closedSlab S).indicator fun p =>
      componentMap L.frame p (L.rest p α - L.rest p ν)) =
        fun p => L.restArray α p - L.restArray ν p := by
    funext p
    by_cases hp : p ∈ closedSlab S
    · simp only [restArray,indicator_of_mem hp,map_sub]
    · simp only [restArray,indicator_of_notMem hp,sub_zero]
  have hs : (Function.support fun p => L.restArray α p - L.restArray ν p) ⊆
      Icc 0 S ×ˢ Metric.closedBall 0 (2*R) := fun p hp => by
    refine ⟨?_,mem_closedBall_zero_iff.mpr ?_⟩
    · by_contra hn
      have h := L.restArray_outside (p := p) fun h => hn h.1
      exact hp (by simp only [congrFun h α,congrFun h ν,sub_zero])
    · by_contra hn
      have h := L.restArray_far (p := p) (not_le.mp hn).le
      exact hp (by simp only [congrFun h α,congrFun h ν,sub_zero])
  haveI : IsFiniteMeasure ((slabVolume L.slab).restrict
      (Icc 0 S ×ˢ Metric.closedBall (0:Space) (2*R))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact Comparison.volume_finite L.buffer.toBufferSlab (by linarith [L.R_pos])⟩
  refine (L.bulk_components _ q).trans ?_
  rw [h₁,← eLpNorm_restrict_eq_of_support_subset hs]
  refine (Comparison.angle_increment (f := fun p θ => L.restArray θ p)
    (fun p => (L.restArray_smooth p).of_le (by simp)) L.restArray_measurable
    (by rcases hq with rfl | rfl <;> norm_num) (by rcases hq with rfl | rfl <;> norm_num)
    (fun θ ϑ hϑ => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (L.deriv_volume hK hϑ hq)) α ν).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

omit hK

/-- The volume norm of `Y°`. -/
theorem rest_volume {I : Set ℝ} (θ : Sphere) : L.bulk I 6 (fun p => L.rest p θ) ≤
    ENNReal.ofReal (volumeCost A (BufferSlab.phaseConst A Λ I₀ (3*R)) 6 *
      (residualCost T prof*η)) := by
  haveI : Nontrivial (planeAt θ) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [Angular.planeAt_finrank]; norm_num)
  obtain ⟨ϑ,hϑ⟩ := exists_norm_eq (planeAt θ) zero_le_one
  refine (L.bulk_components _ 6).trans ?_
  have h := L.volume_norm θ (L.restArray_measurable θ).norm (fun p _ hx => ?_)
    (q := 6) (c := residualCost T prof*η) (by norm_num) (by norm_num) fun v => ?_
  · rwa [eLpNorm_norm] at h
  · rw [congrFun (L.restArray_far hx) θ,norm_zero]
  · refine le_trans ?_ (((L.face v θ).bulk_eq L.coordinates 6 _).ge.trans
      ((L.split.residual_faces v hϑ).1.2 6 (.inr rfl)))
    refine eLpNorm_mono_ae ?_
    filter_upwards [L.comparison.base.face_mem v θ] with p hp
    rw [norm_norm,restArray,indicator_of_mem (show p ∈ closedSlab S from ⟨hp.1,mem_univ _⟩)]
    exact ((componentMap_norm _ _ _).trans (spatialLength_screen L.frame hp.1
      (L.screen hp.1 θ).2)).trans_le ((L.rest_le θ).trans (le_abs_self _))

end Localized

end Curvature.Optical.MassiveShear
