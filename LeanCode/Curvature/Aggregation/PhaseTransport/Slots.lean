import Curvature.Aggregation.PhaseTransport.Joint
import Curvature.Dispersive.Rays.Regularity

/-!
# The kernel of the transport equation

Algebraic part of Lemma `st:aggregation:phase`. The kernel `J_ω w_ω^{⊗k}` is jointly smooth. Its
covariant derivative is the product rule over the slots. Along `n L_ν` the increment equation
separates the common endomorphism from the remainder, and the derivative of the phase is
`n b⁻¹|w|²/(2Λ)`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Spectral
open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.AngularGeometry.PositivePhase
open Optical.ClosedData (coords)
open Optical.Slab (side coord)
open Chart (Lin slotAction slotAction_apply)
open Function (update)

section Products

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

theorem prodCov_add (α β γ : V →L[ℝ] ℝ) (i : Fin r) :
    prodCov (update (fun _ => α) i (β + γ)) =
      prodCov (update (fun _ => α) i β) + prodCov (update (fun _ => α) i γ) := by
  ext m
  rw [add_apply,prodCov_update,prodCov_update,prodCov_update,add_apply,add_mul]

theorem pull_prodCov (A : V →L[ℝ] V) (α : V →L[ℝ] ℝ) :
    pull A (prodCov fun _ : Fin r => α) = prodCov fun _ => α.comp A := rfl

end Products

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} {P : PositivePhase D ChartPlane (univ : Set Sphere)} {r : ℕ}
    {T : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℝ} {χ : OpenPartialHomeomorph M E} {p : ℝ × M}
    {G : ℝ × M → Sphere → ℝ} {Y Z : ℝ × M → Sphere → ℝ × E}

section Fields

theorem joint_constant {Y : ℝ × M → ℝ × E} (hY : SmoothVector J Y) :
    P.JointVector fun p _ => Y p := fun χ hχ _ _ => .lift (a := rep χ Y) (hY χ hχ)

theorem joint_lapse : P.JointFunction fun p _ => D.n p := fun _ hχ _ hψ =>
  .lift (P.optics hχ hψ).smooth_n

theorem joint_phase : P.JointFunction fun p θ => P.phase θ p := fun _ hχ _ hψ =>
  P.smooth_uIn hχ hψ

theorem vector_smul (hG : P.JointFunction G) (hY : P.JointVector Y) :
    P.JointVector fun p θ => G p θ • Y p θ := fun χ hχ ψ hψ =>
  (ContDiffOn.smul (hG χ hχ ψ hψ) (hY χ hχ ψ hψ)).congr fun _ _ => map_smul (frame χ _) _ _

theorem vector_sub (hY : P.JointVector Y) (hZ : P.JointVector Z) :
    P.JointVector fun p θ => Y p θ - Z p θ := fun χ hχ ψ hψ =>
  (ContDiffOn.sub (hY χ hχ ψ hψ) (hZ χ hχ ψ hψ)).congr fun _ _ => map_sub (frame χ _) _ _

theorem tensor_smul (hG : P.JointFunction G) (hT : P.JointTensor T) :
    P.JointTensor fun p θ => G p θ • T p θ := fun χ hχ ψ hψ =>
  ContDiffOn.smul (hG χ hχ ψ hψ) (hT χ hχ ψ hψ)

theorem joint_covT (hT : P.JointTensor T) (hY : P.JointVector Y) :
    P.JointTensor fun p θ => D.covT p (fun q => T q θ) (Y p θ) :=
  .of fun _ hψ => ⟨_,fun _ hθ => (hT.comp hψ hθ).covT hθ (hY.comp hψ hθ)⟩

theorem function_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × M → Sphere → F}
    (hf : P.JointFunction f) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ChartSmooth J χ fun z θ => coord χ (fun p => f p θ) z := fun ψ hψ =>
  ContDiffOn.mono (hf χ hχ ψ hψ) (prod_mono_right fun _ h => ⟨h,mem_univ _⟩)

theorem vector_chart (hY : P.JointVector Y) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ChartSmooth J χ fun z θ => rep χ (fun p => Y p θ) z := fun ψ hψ =>
  ContDiffOn.mono (hY χ hχ ψ hψ) (prod_mono_right fun _ h => ⟨h,mem_univ _⟩)

variable (P) in
theorem joint_increment (Λ : ℝ) (ν : Sphere) :
    P.JointVector fun p θ => normalIncrement P Λ θ ν p := by
  have h1 : P.JointVector fun p _ => P.L p ν := joint_constant (P.smooth_L (mem_univ ν))
  have h2 := vector_sub (Dispersive.Rays.joint_L (P := P)) h1
  have h3 : P.JointFunction fun _ _ => √Λ := fun _ _ _ _ => .const _
  have h4 := vector_smul h3 h2
  simpa only [normalIncrement,normalGap_L] using h4

end Fields

section Kernel

theorem metricIn_preferred (p : ℝ × M) :
    D.metricIn (preferred p) (coords (preferred p) p) = D.metric p :=
  ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => by
    have h := D.metricIn_frame (preferred_atlas p) (preferred_source p) X Y
    rwa [frame_preferred,frame_preferred] at h

theorem metric_comm (hp : p.1 ∈ J.carrier) (X Y : ℝ × E) : D.metric p X Y = D.metric p Y X := by
  rw [← metricIn_preferred p]
  exact D.metricIn_symm (z := coords (preferred p) p)
    ⟨hp,(preferred p).map_source (preferred_source p)⟩ (preferred_atlas p) X Y

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The kernel in a product chart. -/
theorem kernel_chart (Λ : ℝ) (ν θ : Sphere) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : ℝ × E}
    (hz : z ∈ region J χ) : repT χ (fun q => kernel (r := r) P Λ ν G q θ) z =
      coord χ (fun q => G q θ) z •
        prodCov fun _ => D.metricIn χ z (rep χ (normalIncrement P Λ θ ν) z) := by
  obtain ⟨q,hq,hx,rfl⟩ := region_point hz
  rw [repT_coords hx,coord_apply hx,rep_coords hx]
  change G q θ • pull (frame χ q).inverse (prodCov fun _ => slope P Λ ν q θ) = _
  rw [pull_prodCov]
  refine congrArg (fun α : ℝ × E →L[ℝ] ℝ => G q θ • prodCov fun _ => α)
    (ContinuousLinearMap.ext fun X => ?_)
  have h1 := D.metricIn_frame hχ hx (normalIncrement P Λ θ ν q) ((frame χ q).inverse X)
  rw [frame_inverse hχ hx] at h1
  exact h1.symm

variable (P) in
/-- The kernel `J_ω w_ω^{⊗k}` is jointly smooth. -/
theorem joint_kernel (Λ : ℝ) (ν : Sphere) (hG : P.JointFunction G) :
    P.JointTensor (kernel (r := r) P Λ ν G) := fun χ hχ ψ hψ => by
  have h1 : (P.optics hχ hψ).Smooth fun q => D.metricIn χ q.1
      (vectorIn χ ψ (fun p θ => normalIncrement P Λ θ ν p) q) :=
    ContDiffOn.clm_apply (P.optics hχ hψ).smooth_metric (joint_increment P Λ ν χ hχ ψ hψ)
  have h2 : (P.optics hχ hψ).Smooth fun q => prodCov fun _ : Fin r => D.metricIn χ q.1
      (vectorIn χ ψ (fun p θ => normalIncrement P Λ θ ν p) q) :=
    prodCov_smooth.comp_contDiffOn (contDiffOn_pi.mpr fun _ => h1)
  refine (ContDiffOn.smul (hG χ hχ ψ hψ) h2).congr fun q hq => ?_
  exact kernel_chart Λ ν (ψ.symm q.2) hχ hq.1

variable (Λ : ℝ) (ν : Sphere) (hG : P.JointFunction G) (hp : p.1 ∈ J.carrier) (θ : Sphere)
include hG hp

/-- The product rule for the kernel over its slots. -/
theorem covT_kernel (X : ℝ × E) : D.covT p (fun q => kernel (r := r) P Λ ν G q θ) X =
    diff J (fun q => G q θ) p X • prodCov (fun _ => slope P Λ ν p θ) +
      G p θ • ∑ i, prodCov (update (fun _ => slope P Λ ν p θ) i
        (D.metric p (D.cov p (normalIncrement P Λ θ ν) X))) := by
  have hχ := preferred_atlas (E := E) p
  have hx := preferred_source (E := E) p
  have hz := point_region (E := E) hp
  have hu := side_point J E (z := coords (preferred (E := E) p) p) hp
  set χ := preferred (E := E) p
  set z := coords χ p
  let S := D.chart hχ (isOpen_univ (X := ℝ))
  have hq : (z,(0:ℝ)) ∈ S.R := ⟨hz,mem_univ _⟩
  have h1 := (tensor_chart (joint_kernel (r := r) P Λ ν hG) hχ).has hz θ
  have h2 := (function_chart hG hχ).has hz θ
  have h3 := (vector_chart (joint_increment P Λ ν) hχ).has hz θ
  have h4 : HasFDerivWithinAt (D.metricIn χ) (fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z)
      (side J.carrier E) z := Patch.Smooth.hasD S.smooth_metric hq
  have h5 (U V : ℝ × E) : fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z X U V =
      D.metricIn χ z (D.ΓIn χ z X U) V + D.metricIn χ z U (D.ΓIn χ z X V) :=
    LocalMetric.compatible_const hq X U V
  have h6 := h4.clm_apply h3
  ext m
  have h7 : HasFDerivWithinAt (fun w => coord χ (fun q => G q θ) w * ∏ i, D.metricIn χ w
      (rep χ (fun q => normalIncrement P Λ θ ν q) w) (m i)) _ (side J.carrier E) z :=
    h2.mul (HasFDerivWithinAt.finsetProd (u := Finset.univ) fun i _ =>
      ((ContinuousLinearMap.apply ℝ ℝ (m i)).hasFDerivAt.comp_hasFDerivWithinAt z h6))
  have h8 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × E) ℝ
    m).hasFDerivAt.comp_hasFDerivWithinAt z h1
  have h9 (w : ℝ × E) (hw : w ∈ region J χ) :
      repT χ (fun q => kernel (r := r) P Λ ν G q θ) w m = coord χ (fun q => G q θ) w *
        ∏ i, D.metricIn χ w (rep χ (fun q => normalIncrement P Λ θ ν q) w) (m i) := by
    rw [kernel_chart Λ ν θ hχ hw]
    rfl
  have h10 := DFunLike.congr_fun (hu.eq h8 (h7.congr_of_eventuallyEq
    (by filter_upwards [region_nhds J hx] with w hw using h9 w hw) (h9 z hz))) X
  have h11 : rep χ (fun q => normalIncrement P Λ θ ν q) z = normalIncrement P Λ θ ν p :=
    rep_preferred _ p
  have h12 : D.metricIn χ z = D.metric p := metricIn_preferred p
  have h13 : coord χ (fun q => G q θ) z = G p θ := coord_apply hx _
  have h14 (i : Fin r) : D.metricIn χ z (fderivWithin ℝ (fun z => rep χ
      (fun p => normalIncrement P Λ θ ν p) z) (side J.carrier E) z X) (m i) +
        fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z X
          (rep χ (fun q => normalIncrement P Λ θ ν q) z) (m i) =
      D.metric p (D.cov p (normalIncrement P Λ θ ν) X) (m i) +
        slope P Λ ν p θ (D.ΓIn χ z X (m i)) := by
    rw [h5,h12,← add_assoc,← add_apply,← map_add,h11]
    refine congrArg (fun Z => D.metric p Z (m i) + slope P Λ ν p θ (D.ΓIn χ z X (m i))) ?_
    rw [← h11]
    rfl
  have h15 : (fderivWithin ℝ (repT χ fun q => kernel (r := r) P Λ ν G q θ) (side J.carrier E) z X)
      m = G p θ * ∑ i, (∏ j ∈ Finset.univ.erase i, slope P Λ ν p θ (m j)) *
        (D.metric p (D.cov p (normalIncrement P Λ θ ν) X) (m i) +
          slope P Λ ν p θ (D.ΓIn χ z X (m i))) +
      (∏ i, slope P Λ ν p θ (m i)) * diff J (fun q => G q θ) p X := by
    refine h10.trans (congrArg₂ (· + ·) (congrArg₂ (· * ·) h13 ?_) (congrArg (· * _) ?_))
    · have h16 (L : Fin r → ℝ × E →L[ℝ] ℝ) : (∑ i, L i) X = ∑ i, L i X := sum_apply _ _ _
      refine (h16 _).trans (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) (h14 i))
      rw [h11,h12]
      rfl
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [h11,h12]
      rfl
  have h16 : repT χ (fun q => kernel (r := r) P Λ ν G q θ) z = kernel P Λ ν G p θ :=
    repT_preferred _ p
  have h17 (i : Fin r) : kernel P Λ ν G p θ (update m i (D.ΓIn χ z X (m i))) = G p θ *
      (slope P Λ ν p θ (D.ΓIn χ z X (m i)) *
        ∏ j ∈ Finset.univ.erase i, slope P Λ ν p θ (m j)) :=
    congrArg (G p θ * ·) (prodCov_slot _ i m _)
  have h18 : ∑ i, (∏ j ∈ Finset.univ.erase i, slope P Λ ν p θ (m j)) *
      (D.metric p (D.cov p (normalIncrement P Λ θ ν) X) (m i) +
        slope P Λ ν p θ (D.ΓIn χ z X (m i))) =
      ∑ i, D.metric p (D.cov p (normalIncrement P Λ θ ν) X) (m i) *
        ∏ j ∈ Finset.univ.erase i, slope P Λ ν p θ (m j) +
      ∑ i, slope P Λ ν p θ (D.ΓIn χ z X (m i)) *
        ∏ j ∈ Finset.univ.erase i, slope P Λ ν p θ (m j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change (fderivWithin ℝ (repT χ fun q => kernel (r := r) P Λ ν G q θ) (side J.carrier E) z X) m -
    slotAction (E := ℝ × E) r (D.ΓIn χ z X) (repT χ (fun q => kernel P Λ ν G q θ) z) m =
      diff J (fun q => G q θ) p X * (∏ i, slope P Λ ν p θ (m i)) + G p θ * (∑ i, prodCov
        (update (fun _ => slope P Λ ν p θ) i
          (D.metric p (D.cov p (normalIncrement P Λ θ ν) X)))) m
  rw [h15,h16,slotAction_apply,sum_apply,h18]
  simp only [h17,prodCov_update,← Finset.mul_sum]
  ring

/-- Along `n L_ν` the increment equation separates the common endomorphism from the remainder. -/
theorem covT_transport : D.covT p (fun q => kernel (r := r) P Λ ν G q θ) (D.n p • P.L p ν) =
    slotAction (E := ℝ × E) r (metricAdjoint D p (transportEnd P ν p)) (kernel P Λ ν G p θ) +
      D.n p • kernel P Λ ν (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) p θ +
        remainder P Λ ν G p θ := by
  have h1 : P.L p ν = P.L p θ + (P.N p ν - P.N p θ) := by
    rw [PositivePhase.L,PositivePhase.L]
    abel
  have h2 : diff J (fun q => G q θ) p (D.n p • P.L p ν) =
      D.n p * diff J (fun q => G q θ) p (P.L p θ) +
        D.n p * diff J (fun q => G q θ) p (P.N p ν - P.N p θ) := by
    rw [map_smul,h1,map_add,smul_eq_mul,mul_add]
  have h3 : slotAction (E := ℝ × E) r (metricAdjoint D p (transportEnd P ν p))
      (kernel P Λ ν G p θ) = G p θ • ∑ i, prodCov (update (fun _ => slope P Λ ν p θ) i
        (D.metric p (transportEnd P ν p (normalIncrement P Λ θ ν p)))) := by
    ext m
    rw [slotAction_apply,smul_apply,sum_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prodCov_update]
    change G p θ • prodCov (fun _ => slope P Λ ν p θ) (update m i _) = _
    rw [prodCov_slot,slope,metric_comm hp (normalIncrement P Λ θ ν p),metricAdjoint_pair hp,
      metric_comm hp (m i)]
  rw [covT_kernel Λ ν hG hp θ,normalIncrement_transport hp (mem_univ θ) (mem_univ ν) Λ,h2,h3]
  simp only [remainder,kernel,map_add,prodCov_add,Finset.sum_add_distrib,smul_add,add_smul,
    smul_smul]
  abel

omit hG in
/-- The derivative of the phase of an angle along the centre generator. -/
theorem phase_transport (hΛ : 0 < Λ) : diff J (P.phase θ) p (D.n p • P.L p ν) =
    D.n p / (2 * Λ) * ((P.b p θ)⁻¹ *
      D.metric p (normalIncrement P Λ θ ν p) (normalIncrement P Λ θ ν p)) := by
  obtain ⟨h1,h2,-⟩ := gap_identities (P := P) hp (mem_univ θ) (mem_univ ν)
  have h3 : P.L p ν = P.L p θ - normalGap P θ ν p := by
    rw [normalGap_L]
    abel
  have h4 : D.metric p (P.L p θ) (P.L p θ) = 0 := (P.laws hp (mem_univ θ)).LL
  have h5 : D.metric p (P.L p θ) (normalGap P θ ν p) =
      1/2 * D.metric p (normalGap P θ ν p) (normalGap P θ ν p) := by
    rw [metric_comm hp,PositivePhase.L,map_add,h1,h2,zero_add]
  have h6 : D.metric p (normalIncrement P Λ θ ν p) (normalIncrement P Λ θ ν p) =
      Λ * D.metric p (normalGap P θ ν p) (normalGap P θ ν p) := by
    rw [normalIncrement,map_smul,map_smul,smul_apply,smul_smul,smul_eq_mul,
      Real.mul_self_sqrt hΛ.le]
  rw [du_pair P hp (mem_univ θ),map_smul,h3,map_sub,h4,h5,h6,smul_eq_mul]
  field_simp
  ring

end Kernel

end Curvature.Aggregation.PhaseTransport
