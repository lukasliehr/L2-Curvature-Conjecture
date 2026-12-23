import Curvature.Optical.Alignment.NormalCoefficients
import Curvature.Optical.FixedFace.Broad.Continuity
import Curvature.Optical.MassiveShear.ShearRow

/-!
# Component lists of the screen fields on a face

For Lemmas `st:fd115-3:shear-equation` and `st:fd115-3:energy`. The components of a screen field in
the parallel frame are its values on the screen vectors of the face. The product rule
`∇̸(nF) = n(κ - κ̄)⊗F + n∇̸F` holds in these components, since `d_Pn = n(κ - κ̄)`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open Dispersive.Rays (TransportedDatum)
open Function (update)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Sharp.Frame (ListSpace Word words)
open Slab (side)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {Λ S : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

section Values
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (ϑ : TangentSpace (𝓡 2) θ)
  (p X Y : Event)

/-- The slot field of the differentiated shear of a transported datum. -/
def shearSlot : SlotField 2 := fun p => two ((T.phase σ).dchi p θ ϑ)

/-- The slot field `W♭` of a transported datum. -/
def flatSlot : SlotField 1 := fun p => one (T.slab.metric p ((T.phase σ).W p θ ϑ))

theorem kappa_value : kappaField T σ θ p ![X] = ((T.phase σ).jet p θ).kappa X := rfl

theorem kappaBar_value : kappaBarField T σ θ p ![X] = ((T.phase σ).jet p θ).U X := rfl

theorem zeta_value : zetaField T σ θ p ![X] = ((T.phase σ).jet p θ).zeta X := rfl

theorem chi_value : chiField T σ θ p ![X,Y] = ((T.phase σ).jet p θ).chi X Y := rfl

theorem shear_value : shearSlot T σ θ ϑ p ![X,Y] = (T.phase σ).dchi p θ ϑ X Y := rfl

theorem flat_value : flatSlot T σ θ ϑ p ![X] = T.slab.metric p ((T.phase σ).W p θ ϑ) X := rfl

/-- The differentiated shear is a smooth screen tensor. -/
theorem shear_tensor : (T.phase σ).ScreenTensor θ (shearSlot T σ θ ϑ) where
  smooth := (PositivePhase.comp_dchi (P := T.phase σ) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle (mem_univ θ)) ϑ).regular
      (PositivePhase.preferred_angle (mem_univ θ))
  screen _ hp := ContinuousMultilinearMap.ext fun m =>
    (PositivePhase.dchi_left hp (mem_univ θ) _ (m 0) _).trans
      (PositivePhase.dchi_right hp (mem_univ θ) _ _ (m 1))

theorem chi_tensor : (T.phase σ).ScreenTensor θ (chiField T σ θ) :=
  MassiveShear.screen_tensor (MassiveShear.chi_screen (T.phase σ)) (mem_univ θ)

theorem zeta_tensor : (T.phase σ).ScreenTensor θ (zetaField T σ θ) :=
  MassiveShear.screen_tensor (MassiveShear.zeta_screen (T.phase σ)) (mem_univ θ)

end Values

namespace FaceSetting

variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {z : ℝ × R₂}
  {C : FaceChart T σ θ} {c K : ℝ} (Q : FaceSetting C c K) {r : ℕ} {F : SlotField r}

/-- The component list of a field in the parallel frame of a face. -/
abbrev list (F : SlotField r) : ℝ × R₂ → ListSpace (0+r) := Q.A.entries (C.planeField c F)

theorem list_one (F : SlotField 1) (z : ℝ × R₂) (J : Word 1) :
    (Q.list F z : ListSpace 1) J = F (C.face c z) ![Q.screen z (J 0)] := by
  refine (Q.entries_apply F z J).trans (congrArg _ ?_)
  funext i
  fin_cases i
  rfl

theorem list_two (F : SlotField 2) (z : ℝ × R₂) (J : Word 2) :
    (Q.list F z : ListSpace 2) J = F (C.face c z) ![Q.screen z (J 0),Q.screen z (J 1)] := by
  refine (Q.entries_apply F z J).trans (congrArg _ ?_)
  funext i
  fin_cases i <;> rfl

theorem list_three (F : SlotField 3) (z : ℝ × R₂) (J : Word 3) : (Q.list F z : ListSpace 3) J =
    F (C.face c z) ![Q.screen z (J 0),Q.screen z (J 1),Q.screen z (J 2)] := by
  refine (Q.entries_apply F z J).trans (congrArg _ ?_)
  funext i
  fin_cases i <;> rfl

/-- The multiple of a screen tensor by the lapse is a screen tensor. -/
theorem _root_.Curvature.Optical.Alignment.lapse_tensor (hF : (T.phase σ).ScreenTensor θ F) :
    (T.phase σ).ScreenTensor θ fun q => T.slab.n q • F q where
  smooth χ hχ := ((T.slab.smooth_lapse χ hχ).smul (hF.smooth χ hχ)).congr fun _ _ => rfl
  screen p hp := by
    have h := hF.screen p hp
    refine ContinuousMultilinearMap.ext fun m => ?_
    exact congrArg (fun x : ℝ => T.slab.n p * x) (DFunLike.congr_fun h m)

/-- The product rule for the lapse in the frame of a face. -/
theorem nabla_lapse (hF : (T.phase σ).ScreenTensor θ F) (hz : z ∈ 𝓧) (a : Fin 2)
    (w : Fin r → Fin 2) : (T.phase σ).nabla θ (fun q => T.slab.n q • F q) (C.face c z)
      (Matrix.vecCons (Q.screen z a) fun i => Q.screen z (w i)) =
    T.slab.n (C.face c z) * ((kappaField T σ θ (C.face c z) ![Q.screen z a] -
      kappaBarField T σ θ (C.face c z) ![Q.screen z a]) *
        F (C.face c z) fun i => Q.screen z (w i)) +
      T.slab.n (C.face c z) * (T.phase σ).nabla θ F (C.face c z)
        (Matrix.vecCons (Q.screen z a) fun i => Q.screen z (w i)) := by
  have hA := face_along C c hz
  have hp : (C.face c z).1 ∈ Icc 0 S := hz.1
  have hm : MapsTo (C.face c) 𝓧 (side (Icc (0:ℝ) S) Space) := fun y hy => ⟨hy.1,mem_univ _⟩
  have hn : DifferentiableWithinAt ℝ T.slab.n (side (Icc (0:ℝ) S) Space) (C.face c z) :=
    (T.slab.lapse_smoothWithin hp).differentiableWithinAt (by simp)
  let V : ℝ × R₂ := (0,Q.A.e z.1 z.2 a)
  have hV : fderivWithin ℝ (C.face c) 𝓧 z V = Q.screen z a := face_tangent_space C c hz _
  have h₀ (H : SlotField r) : (T.phase σ).nabla θ H (C.face c z)
      (Matrix.vecCons (Q.screen z a) fun i => Q.screen z (w i)) =
        (T.phase σ).DP θ H (C.face c z) (Q.screen z a) fun i => Q.screen z (w i) := by
    change (T.phase σ).DP θ H (C.face c z) ((T.phase σ).proj (C.face c z) θ (Q.screen z a)) _ = _
    rw [(Q.screenPair hz).fix hp (mem_univ θ) a]
    rfl
  have h₁ := Q.frameComp_deriv hz hF V w
  have h₂ := Q.frameComp_deriv hz (lapse_tensor hF) V w
  have h₃ : fderivWithin ℝ (fun y => Q.frameComp (fun q => T.slab.n q • F q) y w) 𝓧 z V =
      T.slab.n (C.face c z) * fderivWithin ℝ (fun y => Q.frameComp F y w) 𝓧 z V +
        fderivWithin ℝ (T.slab.n ∘ C.face c) 𝓧 z V * Q.frameComp F z w := by
    have h := ((hn.comp z hA.df hm).hasFDerivWithinAt.mul
      ((Q.frameComp_smooth (tensor_smooth hF) w z hz).differentiableWithinAt
        (by simp)).hasFDerivWithinAt).fderivWithin (hA.src z hz)
    refine (DFunLike.congr_fun h V).trans ?_
    simp only [add_apply,smul_apply,smul_eq_mul]
    exact congrArg _ (mul_comm _ _)
  have h₄ : fderivWithin ℝ (T.slab.n ∘ C.face c) 𝓧 z V = T.slab.n (C.face c z) *
      (kappaField T σ θ (C.face c z) ![Q.screen z a] -
        kappaBarField T σ θ (C.face c z) ![Q.screen z a]) := by
    refine ((MassiveShear.Face.fderiv_section (S := S) hz.1 (y := z.2)
      (hn.comp z hA.df hm) (Q.A.e z.1 z.2 a)).2).trans ((lapse_deriv C c hz _).trans ?_)
    have h (H : SlotField 1) : (H (C.face c z) fun _ => lift C c z (Q.A.e z.1 z.2 a)) =
        H (C.face c z) ![Q.screen z a] := congrArg _ (funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl)
    rw [h,h]
  have h₅ (i : Fin r) (k : Fin 2) : Q.frameComp (fun q => T.slab.n q • F q) z (update w i k) =
      T.slab.n (C.face c z) * Q.frameComp F z (update w i k) := rfl
  rw [hV] at h₁ h₂
  rw [h₃,h₁,h₄] at h₂
  simp only [h₅,mul_left_comm _ (T.slab.n (C.face c z)),← Finset.mul_sum] at h₂
  rw [h₀,h₀]
  change _ = T.slab.n (C.face c z) * (_ * Q.frameComp F z w) + _
  linear_combination -h₂

/-- The components of `∇̸(nχ)` in the frame of a face. -/
theorem lapse_chi (hz : z ∈ 𝓧) (J : Word 3) : (Q.list ((T.phase σ).nabla θ fun q =>
    T.slab.n q • chiField T σ θ q) z : ListSpace 3) J = T.slab.n (C.face c z) *
      ((((T.phase σ).jet (C.face c z) θ).kappa (Q.screen z (J 0)) -
        ((T.phase σ).jet (C.face c z) θ).U (Q.screen z (J 0))) *
          ((T.phase σ).jet (C.face c z) θ).chi (Q.screen z (J 1)) (Q.screen z (J 2))) +
      T.slab.n (C.face c z) * (T.phase σ).nabla θ (chiField T σ θ) (C.face c z)
        ![Q.screen z (J 0),Q.screen z (J 1),Q.screen z (J 2)] := by
  have h₁ : (fun i : Fin 2 => Q.screen z (Fin.tail J i)) =
      ![Q.screen z (J 1),Q.screen z (J 2)] := by
    funext i
    fin_cases i <;> rfl
  have h₂ := Q.nabla_lapse (chi_tensor T σ θ) hz (J 0) (Fin.tail J)
  rw [h₁,kappa_value,kappaBar_value,chi_value] at h₂
  have h₃ := Q.list_three ((T.phase σ).nabla θ fun q => T.slab.n q • chiField T σ θ q) z J
  refine h₃.trans ?_
  refine Eq.trans ?_ (h₂.trans ?_)
  · congr 1
  · congr 2

/-- The components of the time derivative of a one-slot screen field. -/
theorem list_time_one {F : SlotField 1} (hF : (T.phase σ).ScreenTensor θ F) (hz : z ∈ 𝓧)
    (J : Word 1) : (Q.A.entries (Q.A.Dt (C.planeField c F)) z : ListSpace 1) J =
      T.slab.n (C.face c z) * (T.phase σ).DP θ F (C.face c z) ((T.phase σ).L (C.face c z) θ)
        ![Q.screen z (J 0)] :=
  (congrFun (congrArg _ (congrArg _ (Q.Dt_planeField hF hz))) J).trans
    (Q.list_one (fun p => T.slab.n p • (T.phase σ).DP θ F p ((T.phase σ).L p θ)) z J)

/-- The components of the time derivative of a two-slot screen field. -/
theorem list_time_two {F : SlotField 2} (hF : (T.phase σ).ScreenTensor θ F) (hz : z ∈ 𝓧)
    (J : Word 2) : (Q.A.entries (Q.A.Dt (C.planeField c F)) z : ListSpace 2) J =
      T.slab.n (C.face c z) * (T.phase σ).DP θ F (C.face c z) ((T.phase σ).L (C.face c z) θ)
        ![Q.screen z (J 0),Q.screen z (J 1)] :=
  (congrFun (congrArg _ (congrArg _ (Q.Dt_planeField hF hz))) J).trans
    (Q.list_two (fun p => T.slab.n p • (T.phase σ).DP θ F p ((T.phase σ).L p θ)) z J)

end FaceSetting

end Curvature.Optical.Alignment
