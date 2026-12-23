import Curvature.Optical.Buffer.Angular.HessianSlope
import Curvature.Optical.Buffer.Angular.OrdinaryFrame
import Curvature.Optical.Buffer.Angular.SpatialSize
import Curvature.Optical.CapProducts.WeightedSources.Transport
import Curvature.TransportCap.Symbols

/-!
# Lengths of the ray coefficients in the spatial slots

For Lemma `st:fd136-5:weighted-sources`. The form `χ_θ` vanishes on T, so its observer length is the
length of its spatial slots. The scalar `d_θ = k(N_θ,N_θ) - N_θ(log n)` is bounded by the lengths of
the second form and of `∇log n`, and the slope of a cutoff in the coordinates by its slope for the
slice metric.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab
open Chart (Form Lin)
open TransportCap (spatial tensorLength)

variable {q : FixedChoices} {S η : ℝ} (D : FixedInput q S η)

section Pointwise

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

/-- The length of the spatial slots of a form which vanishes on T is its observer length. -/
theorem spatial_size {A : Form (ℝ × Space)} (h₁ : A (D.slab.T p) = 0)
    (h₂ : ∀ X, A X (D.slab.T p) = 0) : tensorLength D.slab p (spatial A) = D.formLength p A := by
  obtain ⟨c,hc,ho⟩ := D.frame.exists_basis_at hp
  refine (sq_eq_sq₀ (TransportCap.length_nonneg _) (PhaseSlab.size_nonneg _ _)).mp ?_
  rw [TransportCap.spatial_length hp ho]
  refine Eq.trans ?_ (D.frame.size_two_sq hp h₁ h₂).symm
  rw [Fintype.sum_prod_type]
  simp only [hc]

/-- The length of `χ_θ` in the spatial slots. -/
theorem chi_size (θ : Sphere) : tensorLength D.slab p (TransportCap.chiSlots D.phase p θ) =
    D.formLength p (D.chi θ p) :=
  spatial_size D hp (chi_time hp D.phase θ).1 (chi_time hp D.phase θ).2

/-- The length of the increment of `χ` in the spatial slots. -/
theorem chi_jump (θ ν : Sphere) : tensorLength D.slab p
    (TransportCap.chiSlots D.phase p θ - TransportCap.chiSlots D.phase p ν) =
      D.formLength p (D.chi θ p - D.chi ν p) := by
  rw [TransportCap.chiSlots,TransportCap.chiSlots,← TransportCap.spatial_sub]
  refine spatial_size D hp ?_ fun X => ?_
  · rw [_root_.sub_apply,(chi_time hp D.phase θ).1,(chi_time hp D.phase ν).1,sub_zero]
  · rw [_root_.sub_apply,_root_.sub_apply,(chi_time hp D.phase θ).2,(chi_time hp D.phase ν).2,
      sub_zero]

/-- `|k(N,N)| ≤ |k|`. -/
theorem second_normal (θ : Sphere) :
    |D.slab.k p (D.N p θ) (D.N p θ)| ≤ D.formLength p (D.second p) := by
  obtain ⟨b,hb⟩ := exists_adapted (J := Time.Domain.closedInterval D.pos) hp D.phase θ
  refine abs_le_of_sq_le_sq ?_ (PhaseSlab.size_nonneg _ _)
  refine le_trans ?_ (hb.two_sq hp (D.second p)).ge
  have h1 : D.second p (b 3) (b 3) = D.slab.k p (D.N p θ) (D.N p θ) := by
    rw [hb.normal]
    rfl
  rw [← h1]
  refine (Finset.single_le_sum (f := fun j => D.second p (b 3) (b j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ 3)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, D.second p (b i) (b j) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 3)

/-- `|N log n| ≤ |∇log n|`. -/
theorem lapse_normal (θ : Sphere) : |diff (Time.Domain.closedInterval D.pos)
    (fun q => Real.log (D.slab.n q)) p (0,D.N p θ)| ≤
      D.toOpticalSlab.gradLength (fun q => Real.log (D.slab.n q)) p := by
  obtain ⟨b,hb⟩ := exists_adapted (J := Time.Domain.closedInterval D.pos) hp D.phase θ
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _))
    (hb.gradient_sq hp (D.phase.smooth_logn)).ge

end Pointwise

include D in
/-- The Euclidean slope of a cutoff which has the slope `C_K` for the slice metric. -/
theorem cutoff_slope (x : Space) : ‖fderiv ℝ q.ι x‖ ≤ q.CK * √q.Λ := by
  have h0 : ((0:ℝ),x).1 ∈ Icc 0 S := left_mem_Icc.mpr D.pos.le
  have hc : 0 ≤ q.CK := zero_le_one.trans D.cut.one_le_CK
  have hs : SmoothFunction (Time.Domain.closedInterval D.pos) Space fun p => q.ι p.2 :=
    TransportCap.spatial_smooth D.cut.ι_smooth
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 := diff_grad_le (D := D.slab) (p := (0,x)) h0 hs v
  rw [PhaseSlab.diff_slice hs h0 D.slab v] at h1
  have h2 : D.slab.length (0,x) v ≤ √q.Λ * ‖v‖ := by
    refine (Real.sqrt_le_sqrt (D.upper 0 h0 x v)).trans_eq ?_
    rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg v)]
  have h3 : D.slab.length (0,x) (D.slab.grad (0,x) fun p => q.ι p.2) ≤ q.CK :=
    D.cut.dι_le 0 h0 x
  have h4 : mvfderiv 𝓘(ℝ,Space) (fun y => q.ι y) x v = fderiv ℝ q.ι x v := by
    rw [mvfderiv,mfderiv_eq_fderiv]
    rfl
  rw [Real.norm_eq_abs,← h4]
  refine h1.trans ((mul_le_mul h3 h2 (Real.sqrt_nonneg _) hc).trans_eq ?_)
  ring

section Own

/-- A continuous function on the slab is measurable for the face measures. -/
theorem face_measurable {f : ℝ × Space → ℝ} (hf : ContinuousOn f (region S)) (v : ℝ)
    (θ : Sphere) : AEStronglyMeasurable f (PhaseSlab.face D.phase v θ) := by
  have hm : MeasurableSet (region S) := measurableSet_Icc.prod .univ
  rw [← Measure.restrict_eq_self_of_ae_mem
    (PhaseSlab.OpticalSlab.face_mem (Q := D.toOpticalSlab) v θ)]
  exact hf.aestronglyMeasurable hm

/-- The own norm of `d` is bounded by those of `k` and `∇log n`. -/
theorem d_own (θ : Sphere) : D.toOpticalSlab.ownNorm 2 θ (fun p => ‖D.dScalar θ p‖ₑ) ≤
    D.toOpticalSlab.ownNorm 2 θ (fun p => ‖D.formLength p (D.second p)‖ₑ) +
      D.toOpticalSlab.ownNorm 2 θ (fun p =>
        ‖D.toOpticalSlab.gradLength (fun q => Real.log (D.slab.n q)) p‖ₑ) := by
  let g (p : ℝ × Space) : ℝ := (D.phase.jet p θ).qn
  let f (p : ℝ × Space) : ℝ := (D.phase.jet p θ).delta
  have hf : ContinuousOn f (region S) := PhaseSlab.smooth_continuousOn (PhaseSlab.joint_slab
    (.of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_delta hψ hθ⟩) (mem_univ θ))
  have hg : ContinuousOn g (region S) := PhaseSlab.smooth_continuousOn (PhaseSlab.joint_slab
    (.of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_qn hψ hθ⟩) (mem_univ θ))
  refine iSup_le fun v => ?_
  have hm := PhaseSlab.OpticalSlab.face_mem (Q := D.toOpticalSlab) v θ
  calc eLpNorm (fun p => ‖D.dScalar θ p‖ₑ) 2 (PhaseSlab.face D.phase v θ) =
        eLpNorm (f - g) 2 (PhaseSlab.face D.phase v θ) :=
        (eLpNorm_enorm _).trans rfl
    _ ≤ eLpNorm f 2 (PhaseSlab.face D.phase v θ) + eLpNorm g 2 (PhaseSlab.face D.phase v θ) :=
        eLpNorm_sub_le (face_measurable D hf v θ) (face_measurable D hg v θ) one_le_two
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine le_trans (eLpNorm_mono_enorm_ae ?_) (le_iSup (fun v => eLpNorm (fun p =>
            ‖D.formLength p (D.second p)‖ₑ) 2 (PhaseSlab.face D.phase v θ)) v)
          filter_upwards [hm] with p hp
          rw [enorm_eq_self,← ofReal_norm,← ofReal_norm,Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal ((second_normal D hp.1 θ).trans (Real.le_norm_self _))
        · refine le_trans (eLpNorm_mono_enorm_ae ?_) (le_iSup (fun v => eLpNorm (fun p =>
            ‖D.toOpticalSlab.gradLength (fun q => Real.log (D.slab.n q)) p‖ₑ) 2
              (PhaseSlab.face D.phase v θ)) v)
          filter_upwards [hm] with p hp
          rw [enorm_eq_self,← ofReal_norm,← ofReal_norm,Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal ((lapse_normal D hp.1 θ).trans (Real.le_norm_self _))

end Own

end Curvature.Optical.CapProducts
