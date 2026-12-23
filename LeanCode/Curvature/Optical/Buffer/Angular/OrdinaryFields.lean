import Curvature.Optical.Buffer.Angular.OrdinaryLengths
import Curvature.Optical.Buffer.Angular.OrdinaryTrace
import Curvature.Optical.FixedFace.Broad.ShearTransfer
import Curvature.Optical.MassiveShear.ShearRow

/-!
# The ordinary lengths on the signed face

For `st:fd115-1:ordinary`. On the face the lengths of `χ,ζ,κ,κ̄,d,ν,k_P`, of the first derivatives
of `χ,ζ`, of `D_B^Pχ̂`, `Bb`, `Bτ`, `d_Pτ`, `τ` and of the derivatives of `c = b⁻¹τ` are the lengths
of the smooth section fields whose norms the broad ordinary lemma bounds.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Buffer (OrdinaryLength ordinaryLength)
open Cylinder (Base domain)
open MassiveShear (chiHat_screen)
open Projection
open Sharp.Frame (SlabField Smooth)

namespace Charts.Opposite

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {P : SpherePhase B.product}
    {θ : Angular.Sphere} (hC : C.Opposite P θ) {f g : ChartPoint → ℝ}

/-- The differential depends on the values on the slab. -/
theorem diff_on (h : ∀ q ∈ Lapse.slab S, f q = g q) {p : ChartPoint} (hp : p ∈ Lapse.slab S) :
    diff B.times f p = fderivWithin ℝ g (Lapse.slab S) p :=
  (diff_self (B := B) f p).trans (fderivWithin_congr h (h p hp))

include hC

theorem slices_slope (h : ∀ q ∈ Lapse.slab S, f q = g q) :
    C.Slices (fun q => one (P.gradP θ f q)) fun q => one (B.dx g q) := fun q hq w => by
  have h₁ : one (P.gradP θ f q) (fun i => (0,w i)) = diff B.times f q (P.proj q θ (0,w 0)) := rfl
  have h₂ : one (B.dx g q) (fun i => orth (B.g q) (V B C.U q) (w i)) =
      fderivWithin ℝ g (Lapse.slab S) q (0,orth (B.g q) (V B C.U q) (w 0)) := rfl
  rw [h₁,h₂,diff_on h hq,hC.proj hq]
  rfl

theorem slices_chiHat :
    C.Slices (fun q => two (PhaseSlab.chiHat P q θ)) fun q => two (C.shearHat q) :=
  fun q hq w => by
    have h₁ := hC.chi hq (0,w 0) (0,w 1)
    have h₂ : (P.jet q θ).gamma (0,w 0) (0,w 1) =
        B.g q (orth (B.g q) (V B C.U q) (w 0)) (orth (B.g q) (V B C.U q) (w 1)) := by
      change B.metric q (P.proj q θ (0,w 0)) (P.proj q θ (0,w 1)) = _
      rw [hC.proj hq,hC.proj hq,Lapse.Fields.metric_apply,mul_zero,zero_add]
      rfl
    change (P.jet q θ).chi (0,w 0) (0,w 1) -
      PhaseSlab.tau P q θ / 2 * (P.jet q θ).gamma (0,w 0) (0,w 1) = _
    rw [h₁,h₂,hC.tau hq]
    rfl

/-- The screen derivative of a screen tensor has the slice components `∇^P`. -/
theorem slices_DP {r : ℕ} {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ}
    {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} (hF : P.ScreenTensor θ F) (h : C.Slices F R)
    {W W' : ChartPoint → ChartPoint} (hW : ∀ q ∈ Lapse.slab S, W q = W' q) :
    C.Slices (fun q => P.DP θ F q (W q)) fun q => C.nablaP R q (W' q) := fun q hq w => by
  dsimp only
  rw [hW q hq]
  refine (hC.DP_slice hF hq (W' q) w).trans ?_
  rw [h.nablaP hq]
  exact congrArg (nablaE B.toFramed _ q _) (funext fun i => (C.orth_idem hq (w i)).symm)

/-- `D_B^Pχ̂` is on the slab the signed incoming derivative of the shear. -/
theorem slices_incoming : C.Slices (fun q => P.DP θ (fun q => two (PhaseSlab.chiHat P q θ)) q
    (P.B q θ)) C.incomingShear :=
  hC.slices_DP (screen_tensor (chiHat_screen P) (mem_univ θ)) hC.slices_chiHat
    fun _ hq => hC.Lbar hq

theorem amplitude {q : ChartPoint} (hq : q ∈ Lapse.slab S) :
    PhaseSlab.amplitude P q θ = C.quotient q := by
  change (P.b q θ)⁻¹ * PhaseSlab.tau P q θ = _
  rw [hC.b hq,hC.tau hq]
  rfl

end Charts.Opposite

namespace FaceDirection

variable {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η)

/-- The function ℓ on the slab is on the face the length of the smooth section field H. -/
structure FaceLength (ℓ : ChartPoint → ℝ) {r : ℕ} (H : SlabField 0 r) : Prop where
  smooth : Smooth s H
  value : ∀ y ∈ domain s, ℓ (I.point y) = I.leaf.length H y

local notation "ℒ" => ordinaryLength I.wave I.θ
local notation "hs" => full I.slab

/-- The first seven fields in the order of the broad ordinary lemma. -/
theorem length_first (i : Fin 7) :
    I.FaceLength (ℒ (![.chi,.zeta,.kappa,.kappaBar,.d,.nu,.kP] i)) (I.first i) where
  smooth := I.first_smooth i
  value y hy := by
    have h := I.first_length hy i
    fin_cases i <;> exact h.symm

/-- Functions on the slab. -/
theorem length_scalar {f g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab s))
    (hf : ∀ q ∈ Lapse.slab s, |f q| = |g q|) :
    I.FaceLength (fun q => |f q|) (I.coords.onFace I.level g) where
  smooth := I.coords.onFace_smooth I.level hs hg
  value _ hy := (hf _ (I.point_maps hy)).trans (I.coords.length_scalar I.level hs hy g).symm

/-- Section differentials of functions on the slab. -/
theorem length_slope {f g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab s))
    (hf : ∀ q ∈ Lapse.slab s, f q = g q) :
    I.FaceLength (fun q => I.wave.size q I.θ (one (I.wave.gradP I.θ f q)))
      (I.coords.sectionGradient I.level g) where
  smooth := I.coords.sectionGradient_smooth I.level hs hg
  value _ hy := by
    have h₁ := I.opposite.slices_slope hf
    have h₂ := I.opposite.size_face I.level hs hy h₁
    exact h₂

theorem length_tau : I.FaceLength (ℒ .tau) (I.coords.onFace I.level I.coords.tau) :=
  I.length_scalar I.coords.tau_smooth fun _ hq => congrArg abs (I.opposite.tau hq)

theorem length_Bb : I.FaceLength (ℒ .Bb) (I.coords.onFace I.level I.coords.incomingLapse) where
  smooth := I.coords.onFace_smooth I.level hs I.coords.incomingLapse_smooth
  value _ hy := I.opposite.size_incoming I.level hs hy

theorem length_Btau :
    I.FaceLength (ℒ .Btau) (I.coords.onFace I.level I.coords.incomingTrace) :=
  I.length_scalar I.coords.incomingTrace_smooth fun q hq => congrArg abs <| by
    rw [Charts.Opposite.diff_on (fun q hq => I.opposite.tau hq) hq,I.opposite.Lbar hq]
    rfl

theorem length_dPtau :
    I.FaceLength (ℒ .dPtau) (I.coords.sectionGradient I.level I.coords.tau) :=
  I.length_slope I.coords.tau_smooth fun _ hq => I.opposite.tau hq

theorem length_dPc :
    I.FaceLength (ℒ .dPc) (I.coords.sectionGradient I.level I.coords.quotient) :=
  I.length_slope I.coords.quotient_smooth fun _ hq => I.opposite.amplitude hq

theorem length_Lc :
    I.FaceLength (ℒ .Lc) (I.leaf.DL (I.coords.onFace I.level I.coords.quotient)) where
  smooth := I.leaf.DL_smooth (I.coords.onFace_smooth I.level hs I.coords.quotient_smooth)
  value y hy := by
    have hq := I.point_maps hy
    have h₁ : I.leaf.length (I.leaf.DL (I.coords.onFace I.level I.coords.quotient)) y =
        |fderivWithin ℝ I.coords.quotient (Lapse.slab s) (I.point y)
          (L I.slab I.coords.U (I.point y))| :=
      (congrArg (Tensor.metricNorm (I.leaf.flat y))
        (I.coords.DL_onFace I.level hs I.coords.quotient_smooth hy)).trans
          (I.coords.length_scalar I.level hs hy fun p => fderivWithin ℝ I.coords.quotient
            (Lapse.slab s) p (L I.slab I.coords.U p))
    rw [h₁]
    change |diff I.slab.times _ (I.point y) (I.wave.L (I.point y) I.θ)| = _
    rw [Charts.Opposite.diff_on (fun q hq => I.opposite.amplitude hq) hq,I.opposite.L hq]

theorem length_Bc : I.FaceLength (ℒ .Bc) (I.coords.onFace I.level fun p =>
    fderivWithin ℝ I.coords.quotient (Lapse.slab s) p (Lbar I.slab I.coords.U p)) :=
  I.length_scalar ((I.coords.quotient_smooth.fderivWithin I.slab.unique (by simp)).clm_apply
    I.coords.Lbar_contDiff) fun q hq => congrArg abs <| by
      rw [Charts.Opposite.diff_on (fun q hq => I.opposite.amplitude hq) hq,I.opposite.Lbar hq]

theorem length_nablaChi :
    I.FaceLength (ℒ .nablaChi) (I.leaf.gradient (I.coords.shear I.level)) where
  smooth := I.leaf.gradient_smooth (I.coords.shear_smooth I.level hs)
  value _ hy := I.opposite.size_nabla_chi I.level hs hy

theorem length_nablaZeta :
    I.FaceLength (ℒ .nablaZeta) (I.leaf.gradient (I.coords.torsion I.level)) where
  smooth := I.leaf.gradient_smooth (I.coords.torsion_smooth I.level hs)
  value _ hy := I.opposite.size_nabla_zeta I.level hs hy

theorem length_Lchi : I.FaceLength (ℒ .Lchi) (I.leaf.DL (I.coords.shear I.level)) where
  smooth := I.leaf.DL_smooth (I.coords.shear_smooth I.level hs)
  value y hy := by
    rw [I.coords.shear_eq I.level]
    exact I.opposite.size_DL I.level hs hy (screen_tensor (chi_field I.wave) (mem_univ I.θ))
      (two_smooth I.coords.nullForm_smooth) I.opposite.slices_chi

theorem length_Lzeta : I.FaceLength (ℒ .Lzeta) (I.leaf.DL (I.coords.torsion I.level)) where
  smooth := I.leaf.DL_smooth (I.coords.torsion_smooth I.level hs)
  value _ hy := I.opposite.size_DL I.level hs hy
    (screen_tensor (zeta_field I.wave) (mem_univ I.θ)) (one_smooth I.coords.zeta_smooth)
      I.opposite.slices_zeta

theorem length_BchiHat : I.FaceLength (ℒ .BchiHat) (I.coords.incomingField I.level) where
  smooth := I.coords.incomingField_smooth I.level hs
  value _ hy := by
    have h := I.opposite.size_face I.level hs hy I.opposite.slices_incoming
    exact h

end FaceDirection

end Curvature.Optical.FixedFace
