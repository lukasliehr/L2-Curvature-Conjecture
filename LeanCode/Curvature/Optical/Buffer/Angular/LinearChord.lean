import Curvature.Optical.Buffer.Angular.SymbolArrays
import Curvature.Optical.Buffer.Angular.HessianNorm
import Curvature.Optical.Buffer.Angular.ShearGradient
import Curvature.Optical.Buffer.AngularComparison

/-!
# The linearized chord of the normal

Step 2 of `st:a19-angular-symbol:global`. On one target section the comparison theorem bounds
`J_α - J_ν` for all α on the shorter arc from ω to ν. The derivative of `N_α - J_να` along the arc
is `(J_α - J_ν)α'`, so its norm in the frame is at most that of the array, and the integral over the
arc gives `N_ω - N_ν - J_ν(ω-ν)` with a second factor `|ω-ν|`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Initial.CapArea (project)
open Metric (closedBall)
open PhaseSlab (angularD_clm normalD normalJ sectionArea)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) (F : SliceFrame B.slab) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S)

/-- The components of a slice vector in the frame. -/
def frameCoords (p : ℝ × Space) (v : Space) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => B.slab.slice p v (F.E i p)

include hp in
theorem frameCoords_norm (v : Space) : ‖B.frameCoords F p v‖ = B.slab.length p v := by
  rw [EuclideanSpace.norm_eq,length_eq_sqrt,F.slice_square hp]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => sq_abs _)

/-- `J_ωz` is the combination of the columns with the Cartesian components of z. -/
theorem normalJ_columns (θ : Sphere) (z : Space) :
    normalJ B.phase p θ z = ∑ k, z k • B.normalColumn θ k p := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,EuclideanSpace.basisFun_apply]
  rfl

theorem tangent_part (θ : Sphere) (e : planeAt θ) : project θ e.val = e ∧ ⟪(θ : Space),e.val⟫ = 0 :=
  have h : ⟪(θ : Space),e.val⟫ = 0 := PhaseSlab.plane_orthogonal e
  ⟨Subtype.ext (by rw [Initial.Coercivity.project_apply,h,zero_smul,sub_zero]),h⟩

/-- On tangent vectors `J_ω` is the angular differential of the normal. -/
theorem normalJ_tangent (θ : Sphere) (e : planeAt θ) :
    normalJ B.phase p θ e.val = B.dN p θ e := by
  obtain ⟨h1,h2⟩ := tangent_part θ e
  rw [PhaseSlab.normalJ_apply,h1,h2,zero_smul,add_zero]
  rfl

include hp in
/-- The components of `(J_ω - J_ν)e` for a unit tangent vector at ω are bounded by the length of the
difference of the arrays. -/
theorem slot_difference (θ ν : Sphere) (e : planeAt θ) (he : ‖e‖ = 1) :
    ‖(WithLp.toLp 2 fun i => angularD (B.unitEntry F i p) θ e -
      ∑ k, e.val k * B.frameEntry F ν i k p : EuclideanSpace ℝ (Fin 3))‖ ≤
        ‖B.slotArray F p θ - B.slotArray F p ν‖ := by
  have h1 (i : Fin 3) : angularD (B.unitEntry F i p) θ e =
      ∑ k, e.val k * B.frameEntry F θ i k p := by
    have h2 := angularD_clm ((B.slab.slice p).flip (F.E i p))
      (PhaseSlab.normal_smooth B.phase hp (mem_univ θ)) e
    refine h2.trans ?_
    change B.slab.slice p (B.dN p θ e) (F.E i p) = _
    rw [← B.normalJ_tangent,B.normalJ_columns,map_sum,sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    rfl
  have h3 : ∑ k, e.val k ^ 2 = 1 := by
    have h4 : ‖e.val‖ ^ 2 = 1 := by rw [show ‖e.val‖ = 1 from he,one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq] at h4
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  change (angularD (B.unitEntry F i p) θ e - ∑ k, e.val k * B.frameEntry F ν i k p) ^ 2 ≤ _
  rw [h1,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [h3,one_mul]
  exact Finset.sum_congr rfl fun k _ => (sq_abs _).symm

end BufferSlab

/-- The `L²` norm of `N_ω - N_ν - J_ν(ω-ν)` on the part of a section at ω in `B_{3R}`. -/
theorem BufferInput.linear_chord {S Λ I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R)
    {θ ν : Sphere} (hd : ‖θ.val - ν.val‖ ≤ BufferSlab.angleConst 2 Λ I₀ (3*R)) {t : ℝ}
    (ht : t ∈ Icc 0 S) {M : ℝ≥0∞} (hM : ∀ α ∈ shortArc θ ν, ∀ s,
      eLpNorm (fun x => gradSize Q.toBufferSlab (Q.slotArray Q.frame) α (t,x)) 2
          ((sectionArea Q.phase t s α).restrict (closedBall 0 (radiusTwo 2 Λ R))) +
        eLpNorm (fun x => angleSize (Q.slotArray Q.frame) α (t,x)) 2
          ((sectionArea Q.phase t s α).restrict (closedBall 0 (radiusTwo 2 Λ R))) ≤ M) (v : ℝ) :
    eLpNorm (fun x => Q.slab.length (t,x) (Q.N (t,x) θ - Q.N (t,x) ν -
        normalJ Q.phase (t,x) ν (θ.val - ν.val))) 2
          ((sectionArea Q.phase t v θ).restrict (closedBall 0 (3*R))) ≤
      ENNReal.ofReal (π/2 * ‖θ.val - ν.val‖) *
        (ENNReal.ofReal (2 * freezeConst 2 Λ I₀ R * ‖θ.val - ν.val‖) * M) := by
  rcases eq_or_ne θ ν with rfl | h0
  · have h1 : (fun x => Q.slab.length (t,x) (Q.N (t,x) θ - Q.N (t,x) θ -
        normalJ Q.phase (t,x) θ (θ.val - θ.val))) = 0 := funext fun x => by
      rw [sub_self,sub_self,map_zero,sub_zero,length_eq_sqrt,map_zero,Real.sqrt_zero]
      rfl
    rw [h1,eLpNorm_zero]
    exact zero_le
  have h := Q.shortPair h0 hd
  have hA := (BufferInput.freezing_section (Q.slotArray_slab Q.frame) hd ht hM v).1.arc
  let G := Q.frame
  let μ := (sectionArea Q.phase t v θ).restrict (closedBall 0 (3*R))
  haveI : SigmaFinite (sectionArea Q.phase t v θ) := Q.section_sigmaFinite t v θ
  let Φ : ℝ → Space → EuclideanSpace ℝ (Fin 3) := fun s x => WithLp.toLp 2 fun i =>
    Q.unitEntry G i (t,x) (h.arc s) - ∑ k, (h.arc s).val k * Q.frameEntry G ν i k (t,x)
  let Φ' : ℝ → Space → EuclideanSpace ℝ (Fin 3) := fun s x => WithLp.toLp 2 fun i =>
    angularD (Q.unitEntry G i (t,x)) (h.arc s) (h.basis s 0) -
      ∑ k, (h.basis s 0).val k * Q.frameEntry G ν i k (t,x)
  have hu (i : Fin 3) := (Q.unitEntry_time G i ht).of_le (n := ∞) (m := 1) (by simp)
  have hc (x : Space) : ContDiff ℝ 1 fun s => Φ s x := by
    refine contDiff_euclidean.mpr fun i => ?_
    refine (h.contDiff_along (hu i) (contDiff_const (c := x))).sub (ContDiff.sum fun k _ => ?_)
    exact ((contDiff_euclidean.mp h.arc_smooth k).of_le (by simp)).mul contDiff_const
  have hd' (x : Space) (s : ℝ) : HasDerivAt (fun s => Φ s x) (Φ' s x) s := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr fun i => ?_)
    have h1 := h.hasDeriv_along (τ := s) (hu i) (hasDerivAt_const s x)
    rw [map_zero,zero_add] at h1
    refine h1.sub (HasDerivAt.fun_sum fun k _ => ?_)
    have h2 : HasDerivAt (fun s => (h.arc s).val) (h.basis s 0).val s := by
      rw [h.basis_apply]
      exact h.arc_deriv s
    have h3 : HasDerivAt (fun s => (h.arc s).val k) ((h.basis s 0).val k) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s h2
    exact h3.mul_const _
  have hm (s : ℝ) : Measurable (Φ s) := by
    refine Continuous.measurable ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine ((hu i).continuous.comp (continuous_id.prodMk continuous_const)).sub
      (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
    exact slice_continuousOn (Q.frameEntry_contDiff G ν i k).continuousOn ht
  have hN : ∀ s ∈ Icc 0 (roundAngle θ ν), eLpNorm (fun x => deriv (fun s => Φ s x) s) 2 μ ≤
      ENNReal.ofReal (2 * freezeConst 2 Λ I₀ R * ‖θ.val - ν.val‖) * M := fun s hs => by
    have h1 := hA (h.arc s) (h.mem_shortArc.mpr ⟨s,hs,rfl⟩)
    rw [Q.levelNorm_dirac _ _ _ _ ht] at h1
    refine (eLpNorm_mono fun x => ?_).trans h1
    rw [(hd' x s).deriv]
    exact Q.slot_difference G ht (h.arc s) ν (h.basis s 0) ((h.basis s).orthonormal.1 0)
  have h2 := curve_norm hc hm (μ := μ) hN (σ := fun _ => 0) (ρ := fun _ => roundAngle θ ν)
    (.of_forall fun _ => ⟨le_rfl,h.angle.1.le⟩) (.of_forall fun _ => ⟨h.angle.1.le,le_rfl⟩)
  have h3 (x : Space) : ‖Φ 0 x - Φ (roundAngle θ ν) x‖ = Q.slab.length (t,x)
      (Q.N (t,x) θ - Q.N (t,x) ν - normalJ Q.phase (t,x) ν (θ.val - ν.val)) := by
    rw [← Q.frameCoords_norm G ht]
    refine congrArg _ (PiLp.ext fun i => ?_)
    change Q.unitEntry G i (t,x) (h.arc 0) - ∑ k, (h.arc 0).val k * Q.frameEntry G ν i k (t,x) -
      (Q.unitEntry G i (t,x) (h.arc (roundAngle θ ν)) -
        ∑ k, (h.arc (roundAngle θ ν)).val k * Q.frameEntry G ν i k (t,x)) =
          Q.slab.slice (t,x) (Q.N (t,x) θ - Q.N (t,x) ν - normalJ Q.phase (t,x) ν (θ.val - ν.val))
            (G.E i (t,x))
    have h4 : Q.slab.slice (t,x) (normalJ Q.phase (t,x) ν (θ.val - ν.val)) (G.E i (t,x)) =
        ∑ k, (θ.val k - ν.val k) * Q.frameEntry G ν i k (t,x) := by
      rw [Q.normalJ_columns,map_sum,sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      rfl
    rw [h.arc_zero,h.arc_end,map_sub,map_sub,sub_apply,sub_apply,h4]
    simp only [sub_mul,Finset.sum_sub_distrib]
    change _ = Q.unitEntry G i (t,x) θ - Q.unitEntry G i (t,x) ν - _
    ring
  refine (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)).trans_le (h2.trans ?_)
  · rw [h3]
    exact Real.norm_of_nonneg (Real.sqrt_nonneg _)
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h5 := (h.short_subarc (right_mem_Icc.mpr h.angle.1.le)
      (left_mem_Icc.mpr h.angle.1.le)).2.1
    rw [h.arc_zero,h.arc_end,sub_zero,abs_of_pos h.angle.1,norm_sub_rev] at h5
    rwa [sub_zero]

end Curvature.Optical.Buffer
