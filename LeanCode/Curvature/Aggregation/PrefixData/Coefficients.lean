import Curvature.Aggregation.PrefixData.Fields
import Curvature.Dispersive.Rays.Regularity
import Curvature.FIO.Face.Regular
import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.Buffer.Angular.OrdinaryPointwise
import Curvature.Optical.MassiveShear.BlockRules
import Curvature.Optical.MassiveShear.Residual.Fields

/-!
# Pointwise relations of the first face coefficients

For `st:fd147-3:magnitudes`. At every point of the closed slab `G_b = ζ - k₁` with the projected
derivatives, `|∇_NN| = |G_b|`, `|τ| ≤ 2|χ|` and `|k| ≤ |k_P| + 2|k₁| + |ν| + |d|`. The coefficients
are smooth screen tensors up to both caps, so all their lengths are measurable on every face.
-/

open MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Bel.Null (axis)
open Dispersive.Rays (TransportedDatum joint_L joint_d nablaL nablaP)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Strategy.Provisional

section Pointwise
variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ : Sphere)

/-- `G_b = ζ - k₁`, where `k₁` is denoted by `κ` in the coefficients of the phase. -/
theorem logSlope_eq : logSlope P θ = fun q => one (P.jet q θ).zeta - one (P.jet q θ).kappa :=
  funext fun q => ContinuousMultilinearMap.ext fun m =>
    (add_sub_cancel_left ((P.jet q θ).kappa (m 0)) _).symm

/-- `|G_b| ≤ |ζ| + |k₁|`. -/
theorem slopeLength_le (q : Event) : slopeLength P θ q ≤
    P.size q θ (one (P.jet q θ).zeta) + P.size q θ (one (P.jet q θ).kappa) := by
  rw [slopeLength,logSlope_eq]
  exact P.size_sub _ _

/-- `|∇_NN| = |G_b|`, since `∇_NN = (k₁-ζ)^♯`. This holds at the caps as well. -/
theorem normalTurnLength_slope {q : Event} (hq : q.1 ∈ J.carrier) :
    normalTurnLength P θ q = slopeLength P θ q := by
  obtain ⟨b,hb⟩ := Buffer.exists_adapted hq P θ
  have hL := P.laws hq (mem_univ θ)
  have hn : 0 ≤ normalTurnLength P θ q := Real.sqrt_nonneg _
  have hm : 0 ≤ slopeLength P θ q := P.size_nonneg _
  refine (sq_eq_sq₀ hn hm).mp ?_
  have h₁ : normalTurnLength P θ q = PhaseSlab.vsize D q ((0:ℝ),normalTurn P θ q) :=
    (PhaseSlab.vsize_slice (D := D) hq _).symm
  have h₂ : slopeLength P θ q ^ 2 = ((P.jet q θ).zeta - (P.jet q θ).kappa) (b 1) ^ 2 +
      ((P.jet q θ).zeta - (P.jet q θ).kappa) (b 2) ^ 2 := by
    rw [slopeLength,logSlope_eq]
    change P.size q θ (one (P.jet q θ).zeta - one (P.jet q θ).kappa) ^ 2 = _
    rw [← map_sub]
    exact hb.screen_one hq _
  have f₁ : (P.jet q θ).proj (b 1) = b 1 := hb.fix_one hq
  have f₂ : (P.jet q θ).proj (b 2) = b 2 := hb.fix_two hq
  have hs (a : (ℝ × Space) →L[ℝ] ℝ) (Y : ℝ × Space) :
      (P.jet q θ).g ((P.jet q θ).sharp a) Y = a Y := hL.sharp_pair _ _
  have hN {Y : ℝ × Space} (hY : (P.jet q θ).proj Y = Y) :
      D.metric q (((P.jet q θ).DL - (P.jet q θ).DT) (P.N q θ)) Y =
        (P.jet q θ).kappa Y - (P.jet q θ).zeta Y := by
    have a₁ : (P.jet q θ).g ((P.jet q θ).DL (P.jet q θ).N) Y = -(P.jet q θ).zeta Y := by
      have hp : (P.jet q θ).g (P.jet q θ).L Y = 0 := by
        rw [← hY]
        exact hL.L_pair Y
      rw [hL.along_N,map_sub,sub_apply,map_smul,smul_apply,hp,hs,smul_zero,zero_sub]
    have a₂ : (P.jet q θ).k (P.jet q θ).N Y = (P.jet q θ).kappa Y := by
      rw [Jet.kappa_apply,hY]
    rw [Jet.k_apply] at a₂
    change (P.jet q θ).g (((P.jet q θ).DL - (P.jet q θ).DT) (P.jet q θ).N) Y = _
    rw [sub_apply,map_sub,sub_apply,a₁]
    linarith
  rw [h₁,normalTurn,Buffer.normal_pairs P θ hq hb,h₂,Fin.sum_univ_two]
  change D.metric q (((P.jet q θ).DL - (P.jet q θ).DT) (P.N q θ)) (b 1) ^ 2 +
    D.metric q (((P.jet q θ).DL - (P.jet q θ).DT) (P.N q θ)) (b 2) ^ 2 = _
  rw [hN f₁,hN f₂,sub_apply,sub_apply]
  ring

/-- The lengths of the nine coefficients `G_b, ∇_NN, τ, χ, d, k_P, k₁, ζ, k` of a phase. -/
def coefficientLength (i : Fin 9) (q : Event) : ℝ :=
  ![slopeLength P θ q,normalTurnLength P θ q,|PhaseSlab.tau P q θ|,
    P.size q θ (two (P.jet q θ).chi),|(P.jet q θ).d|,P.size q θ (two (P.jet q θ).eta),
    P.size q θ (one (P.jet q θ).kappa),P.size q θ (one (P.jet q θ).zeta),secondLength D q] i

theorem coefficientLength_nonneg (i : Fin 9) (q : Event) : 0 ≤ coefficientLength P θ i q := by
  fin_cases i
  · exact P.size_nonneg _
  · exact Real.sqrt_nonneg _
  · exact abs_nonneg _
  · exact P.size_nonneg _
  · exact abs_nonneg _
  · exact P.size_nonneg _
  · exact P.size_nonneg _
  · exact P.size_nonneg _
  · exact PhaseSlab.size_nonneg D _

/-- Every coefficient is at most twice the sum of the lengths of `χ,ζ,k₁,d,ν,k_P`. -/
theorem coefficientLength_le (i : Fin 9) {q : Event} (hq : q.1 ∈ J.carrier) :
    coefficientLength P θ i q ≤ 2 * (P.size q θ (two (P.jet q θ).chi) +
      P.size q θ (one (P.jet q θ).zeta) + P.size q θ (one (P.jet q θ).kappa) +
        |(P.jet q θ).d| + |(P.jet q θ).nu| + P.size q θ (two (P.jet q θ).eta)) := by
  have h₁ : 0 ≤ P.size q θ (two (P.jet q θ).chi) := P.size_nonneg _
  have h₂ : 0 ≤ P.size q θ (one (P.jet q θ).zeta) := P.size_nonneg _
  have h₃ : 0 ≤ P.size q θ (one (P.jet q θ).kappa) := P.size_nonneg _
  have h₄ : 0 ≤ P.size q θ (two (P.jet q θ).eta) := P.size_nonneg _
  have h₅ := abs_nonneg (P.jet q θ).d
  have h₆ := abs_nonneg (P.jet q θ).nu
  have h₇ := slopeLength_le P θ q
  fin_cases i
  · change slopeLength P θ q ≤ _
    linarith
  · change normalTurnLength P θ q ≤ _
    rw [normalTurnLength_slope P θ hq]
    linarith
  · change |PhaseSlab.tau P q θ| ≤ _
    linarith [Buffer.tau_le P θ hq]
  · change P.size q θ (two (P.jet q θ).chi) ≤ _
    linarith
  · change |(P.jet q θ).d| ≤ _
    linarith
  · change P.size q θ (two (P.jet q θ).eta) ≤ _
    linarith
  · change P.size q θ (one (P.jet q θ).kappa) ≤ _
    linarith
  · change P.size q θ (one (P.jet q θ).zeta) ≤ _
    linarith
  · change PhaseSlab.size D q (two (Buffer.secondForm D q)) ≤ _
    linarith [Buffer.second_form_le P θ hq]

end Pointwise

/-! ### Smooth screen fields -/

section Fields
variable {S : ℝ} (T : TransportedDatum S) (σ : Sign)

theorem chi_joint : (T.phase σ).ScreenField fun p θ => chiField T σ θ p :=
  MassiveShear.chi_screen (T.phase σ)

theorem zeta_joint : (T.phase σ).ScreenField fun p θ => zetaField T σ θ p :=
  MassiveShear.zeta_screen (T.phase σ)

theorem kappa_joint : (T.phase σ).ScreenField fun p θ => kappaField T σ θ p :=
  MassiveShear.kappa_screen (T.phase σ)

theorem second_joint : (T.phase σ).ScreenField fun p θ => secondField T σ θ p :=
  MassiveShear.eta_screen (T.phase σ)

theorem scalar_joint {f : Event → Sphere → ℝ} (hf : (T.phase σ).JointFunction f) :
    (T.phase σ).ScreenField fun p θ => Dispersive.Rays.scalar (ℝ × Space) (f p θ) :=
  ⟨Dispersive.Rays.joint_scalar hf,fun _ _ _ _ => ContinuousMultilinearMap.ext fun _ => rfl⟩

theorem defect_joint : (T.phase σ).ScreenField fun p θ => defectField T σ θ p :=
  scalar_joint T σ joint_d

theorem slope_joint : (T.phase σ).ScreenField fun p θ => logSlope (T.phase σ) θ p := by
  have h := MassiveShear.ScreenField.sub (zeta_joint T σ) (kappa_joint T σ)
  have he : (fun (p : Event) θ => logSlope (T.phase σ) θ p) =
      fun p θ => zetaField T σ θ p - kappaField T σ θ p :=
    funext fun p => funext fun θ => congrFun (logSlope_eq (T.phase σ) θ) p
  rw [he]
  exact h

variable {T σ} {k : ℕ} {F : Event → Sphere → (ℝ × Space) [×k]→L[ℝ] ℝ}

/-- The length of a screen field is continuous on the closed slab. -/
theorem joint_length (hF : (T.phase σ).ScreenField F) (θ : Sphere) :
    ContinuousOn (fun p => (T.phase σ).size p θ (F p θ)) (Icc 0 S ×ˢ univ) := by
  have h := MassiveShear.screen_tensor hF (mem_univ θ)
  have hs : ContinuousOn (fun p => F p θ) (Icc 0 S ×ˢ univ) :=
    (Buffer.tensor_contDiff h.smooth).continuousOn
  exact (FIO.Face.size_continuousOn (D := T.slab) (π := fun p : Event => p) continuousOn_id
    (fun p hp => hp.1) hs).congr fun p hp => size_observer hp.1 (h.screen p hp.1)

/-- The two projected derivatives of the coefficients are screen fields. -/
theorem joint_derivatives (hF : (T.phase σ).ScreenField F) :
    (T.phase σ).ScreenField (fun p θ => nablaP (T.phase σ) θ (fun q => F q θ) p) ∧
      (T.phase σ).ScreenField fun p θ => nablaL (T.phase σ) θ (fun q => F q θ) p :=
  ⟨hF.nabla,hF.DP joint_L⟩

/-- `|D_PG_b| ≤ |D_Pζ| + |D_Pk₁|` and `|D_L^PG_b| ≤ |D_L^Pζ| + |D_L^Pk₁|`. -/
theorem slope_derivatives (θ : Sphere) {q : Event} (hq : q.1 ∈ Icc 0 S) :
    slopeScreen (T.phase σ) θ q ≤
        (T.phase σ).size q θ (nablaP (T.phase σ) θ (zetaField T σ θ) q) +
          (T.phase σ).size q θ (nablaP (T.phase σ) θ (kappaField T σ θ) q) ∧
      slopeNull (T.phase σ) θ q ≤
        (T.phase σ).size q θ (nablaL (T.phase σ) θ (zetaField T σ θ) q) +
          (T.phase σ).size q θ (nablaL (T.phase σ) θ (kappaField T σ θ) q) := by
  have h₁ := MassiveShear.screen_tensor (zeta_joint T σ) (mem_univ θ)
  have h₂ := MassiveShear.screen_tensor (kappa_joint T σ) (mem_univ θ)
  have he : logSlope (T.phase σ) θ = fun q => zetaField T σ θ q - kappaField T σ θ q :=
    logSlope_eq (T.phase σ) θ
  constructor
  · rw [slopeScreen,he,MassiveShear.nabla_sub h₁ h₂ hq]
    exact (T.phase σ).size_sub _ _
  · rw [slopeNull,he,MassiveShear.ScreenTensor.DP_sub h₁ h₂ hq]
    exact (T.phase σ).size_sub _ _

end Fields

end Curvature.Aggregation.PrefixData
