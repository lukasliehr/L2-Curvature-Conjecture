import Curvature.Optical.MassiveShear.Differentiation.Physical
import Curvature.Optical.PhaseSlab.Expansion

/-!
# The pointwise block equation and its radial derivative

For `st:a19-massive-shear:differentiation`. The fields satisfy `(D+i)U = F_τ` at every point of
the slab. Its projected derivative in the direction `bN` is
`(D+i)D_{bN}U = D_{bN}F_τ - [D_{bN},D]U`, where the commutator is a contraction of the commutators
with the screen derivative. Both terms on the right are square integrable.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (W₂ block₂ stfProject Area)
open PhaseSlab (chiHat tau)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-! ### Trace-free parts and pairs -/

section Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-- The trace-free part of a screen tensor is trace-free. -/
theorem Sheet.stf_stf {F : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    (hF : G.phase.ScreenField F) :
    (G.phase.jet (C.Φ y) θ).stf ((G.phase.jet (C.Φ y) θ).stf (F (C.Φ y) θ)) =
      (G.phase.jet (C.Φ y) θ).stf (F (C.Φ y) θ) := by
  have hc := C.screenPair y
  have h₁ := hF.screen (C.Φ y) C.time θ (mem_univ θ)
  have h₂ := hF.stf.screen (C.Φ y) C.time θ (mem_univ θ)
  have h₃ := hF.stf.stf.screen (C.Φ y) C.time θ (mem_univ θ)
  refine screen_ext C.time (mem_univ θ) hc h₃ h₂ fun w => ?_
  have hw : (fun i => C.E y (w i)) = ![C.E y (w 0),C.E y (w 1)] := by
    funext i
    fin_cases i <;> rfl
  have h (a c : Fin 2) := stf_pair (P := G.phase) (p := C.Φ y) C.time (mem_univ θ) hc h₁ a c
  rw [hw,stf_pair (P := G.phase) (p := C.Φ y) C.time (mem_univ θ) hc h₂]
  simp only [h,Fin.sum_univ_two]
  split_ifs with h₄ h₅ h₅
  · ring
  · exact absurd h₄.symm h₅
  · exact absurd h₅.symm h₄
  · ring

theorem Sheet.imagePair_zero (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.imagePair 0 V y = C.pair 0 V y := by
  rw [imagePair,pair_zero,smul_zero,sub_zero]

end Sheet

section Components

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The components on a face are the components in the chart of the cut. -/
theorem Prepared.face_pair (U : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (V : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : (D.face v θ).pair U V (t.val,y) =
      (D.sheet v θ t).pair (U ((D.sheet v θ t).Φ y)) (V ((D.sheet v θ t).Φ y)) y := by
  have he := D.sheet_E v θ t y
  have h₁ : (fun w : Sharp.Frame.Word 2 => ((U ((D.sheet v θ t).Φ y) fun i =>
      (D.face v θ).E (t.val,y) (w i) : ℝ) : ℂ)) = fun w => ((U ((D.sheet v θ t).Φ y) fun i =>
        (D.sheet v θ t).E y (w i) : ℝ) : ℂ) := by
    simp only [he]
  have h₂ : (fun i : Fin 2 => ((V ((D.sheet v θ t).Φ y) fun k =>
      (D.face v θ).E (t.val,y) (![i] k) : ℝ) : ℂ)) = fun i => ((V ((D.sheet v θ t).Φ y)
        ![(D.sheet v θ t).E y i] : ℝ) : ℂ) := by
    funext i
    rw [he]
    congr 2
    funext k
    fin_cases k
    rfl
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · exact congrArg (fun g => stfProject ℂ (WithLp.toLp 2 g) ![i,j]) h₁
  · exact congrFun h₂ i

end Components

/-! ### The equation at a point -/

section Equation

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S)
include H

/-- The components of the fields on a cut in terms of the smooth extensions. -/
theorem Prepared.Split.components_eq (y : X) : D.components v θ U Z (t.val,y) =
    (D.sheet v θ t).skew (fun p => D.at U t p θ) (fun p => D.at Z t p θ) y := by
  have hu := (H.at_value t ((D.sheet v θ t).κ y) θ).1
  have hz := (H.at_value t ((D.sheet v θ t).κ y) θ).2
  have h₁ := D.face_pair v θ t (fun p => U p θ) 0 y
  have h₂ := D.face_pair v θ t 0 (fun p => Z p θ) y
  change (D.face v θ).pair (fun p => U p θ) 0 (t.val,y) -
    Complex.I • (D.face v θ).pair 0 (fun p => Z p θ) (t.val,y) =
      (D.sheet v θ t).skewPair (D.at U t (t.val,(D.sheet v θ t).κ y) θ)
        (D.at Z t (t.val,(D.sheet v θ t).κ y) θ) y
  rw [h₁,h₂,hu,hz]
  rfl

/-- The trace-free extension of `U`. -/
theorem Prepared.Split.at_stf (x : Space) (θ : Sphere) :
    (D.phase.jet (t.val,x) θ).stf (D.at U t (t.val,x) θ) = D.at U t (t.val,x) θ := by
  rw [(H.at_value t x θ).1]
  exact H.traceFree (t.val,x) t.property θ

/-- The block equation `(D+i)U = F_τ` holds pointwise. -/
theorem Prepared.Split.equation (y : X) :
    shifted (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y)) y =
      D.source v θ (t.val,y) := by
  rw [(H.represents v θ t).unique (D.cutRep_represents v θ t)]
  exact D.cutRep_equation v θ t y

/-- The real form of the block equation at a point of the slab. -/
theorem Prepared.Split.real_equation (x : Space) :
    (blockExpr D.phase θ (fun p => D.at U t p θ) (fun p => D.at Z t p θ) (t.val,x)).1 =
        D.at U t (t.val,x) θ ∧
      (blockExpr D.phase θ (fun p => D.at U t p θ) (fun p => D.at Z t p θ) (t.val,x)).2 +
        D.at Z t (t.val,x) θ = AngularGeometry.one (D.sourceForm (t.val,x) θ) := by
  obtain ⟨y,hy⟩ := D.exists_label (p := (t.val,x)) t.property θ
  set v := D.phase.u (t.val,x,θ)
  obtain ⟨hu,hz⟩ := H.fields t
  obtain ⟨h₁,h₂⟩ := blockExpr_screen hu hz
  have hΦ : (D.sheet v θ t).Φ y = (t.val,x) := hy
  have hp : (t.val,x).1 ∈ Icc 0 S := t.property
  have hs (y : X) : (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf (D.at U t ((D.sheet v θ t).Φ y) θ) =
      D.at U t ((D.sheet v θ t).Φ y) θ := H.at_stf t ((D.sheet v θ t).κ y) θ
  have h₃ := H.equation v θ t y
  rw [funext (H.components_eq v θ t)] at h₃
  have h₃ := ((D.sheet v θ t).shifted_skew y (screen_tensor hu (mem_univ θ))
    (screen_tensor hz (mem_univ θ)) hs).symm.trans h₃
  have h₄ : D.source v θ (t.val,y) =
      (D.sheet v θ t).imagePair 0 (AngularGeometry.one (D.sourceForm ((D.sheet v θ t).Φ y) θ)) y :=
    (D.face_pair v θ t 0 (fun p => AngularGeometry.one (D.sourceForm p θ)) y).trans
      ((D.sheet v θ t).imagePair_zero y _).symm
  rw [h₄] at h₃
  have hf : D.phase.ScreenField fun p θ => AngularGeometry.one (D.sourceForm p θ) :=
    ScreenField.const_smul (gradP_screen (PhaseSlab.joint_tau D.phase)) (√2)⁻¹
  have hq : ((D.sheet v θ t).Φ y).1 ∈ Icc 0 S := (D.sheet v θ t).time
  have hj := (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf_sub
  have hb : (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf (blockExpr D.phase θ
      (fun p => D.at U t p θ) (fun p => D.at Z t p θ) ((D.sheet v θ t).Φ y)).1 =
        (blockExpr D.phase θ (fun p => D.at U t p θ) (fun p => D.at Z t p θ)
          ((D.sheet v θ t).Φ y)).1 := by
    have h₅ := (D.sheet v θ t).stf_stf y (ScreenField.const_smul hz.nabla (-√2))
    have h₆ : (blockExpr D.phase θ (fun p => D.at U t p θ) (fun p => D.at Z t p θ)
        ((D.sheet v θ t).Φ y)).1 = (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf
          ((-√2) • D.phase.nabla θ (fun p => D.at Z t p θ) ((D.sheet v θ t).Φ y)) := by
      change √2 • -(D.phase.jet ((D.sheet v θ t).Φ y) θ).stf _ = _
      simp only [AngularGeometry.Jet.stf,map_smul,smul_apply]
      module
    rw [h₆]
    exact h₅
  have hd {r : ℕ} {A B : (ℝ × Space) [×r]→L[ℝ] ℝ}
      (hA : AngularGeometry.pull (D.phase.proj ((D.sheet v θ t).Φ y) θ) A = A)
      (hB : AngularGeometry.pull (D.phase.proj ((D.sheet v θ t).Φ y) θ) B = B) :
      AngularGeometry.pull (D.phase.proj ((D.sheet v θ t).Φ y) θ) (A - B) = A - B :=
    ContinuousMultilinearMap.ext fun m =>
      congrArg₂ (· - ·) (DFunLike.congr_fun hA m) (DFunLike.congr_fun hB m)
  have ha {r : ℕ} {A B : (ℝ × Space) [×r]→L[ℝ] ℝ}
      (hA : AngularGeometry.pull (D.phase.proj ((D.sheet v θ t).Φ y) θ) A = A)
      (hB : AngularGeometry.pull (D.phase.proj ((D.sheet v θ t).Φ y) θ) B = B) :
      AngularGeometry.pull (D.phase.proj ((D.sheet v θ t).Φ y) θ) (A + B) = A + B :=
    ContinuousMultilinearMap.ext fun m =>
      congrArg₂ (· + ·) (DFunLike.congr_fun hA m) (DFunLike.congr_fun hB m)
  have h₇ := (D.sheet v θ t).imagePair_injective y
    (hd (h₁.screen _ hq θ (mem_univ θ)) (hu.screen _ hq θ (mem_univ θ))) (by ext m; rfl)
    (by rw [hj,hb,hs]) (by simpa using hj 0 0)
    (ha (h₂.screen _ hq θ (mem_univ θ)) (hz.screen _ hq θ (mem_univ θ)))
    (hf.screen _ hq θ (mem_univ θ)) h₃
  rw [hΦ] at h₇
  exact ⟨sub_eq_zero.mp h₇.1,h₇.2⟩

end Equation

end Curvature.Optical.MassiveShear
