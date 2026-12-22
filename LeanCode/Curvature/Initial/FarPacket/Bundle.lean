import Curvature.Initial.FarPacket.Profile
import Curvature.Initial.CompactPair.Basic

/-!
# Lapse and density multipliers of a word

The normalization divides both symbols by the same positive
profile size. Keep the angular background and the derivative
size of the normalized symbol in a common estimate.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε B c Λ : ℝ} (D : Input P ε) (W : Word)

open Bounds (Profile State)
open ScalarAssembly (rho)
open StructuredSymbol (Symbol S1 S2 S3)

def one : Word := ⟨0,fun _ => 1,Profile.one⟩
def lapse : Word := ⟨0,State.lapse,Profile.lapse⟩
def density : Word := ⟨0,State.rho,Profile.density⟩

def times (W : Word) (f : State → ℝ) (hf : Profile 0 f) : Word :=
  ⟨W.index,W.value * f,by simpa only [max_eq_left (show (0:Fin 2) ≤ W.index from
    Fin.zero_le _)] using W.profile.mul hf⟩

def withA (W : Word) := times W State.lapse Profile.lapse
def withρ (W : Word) := times W State.rho Profile.density

theorem amp_lapse (z : Space × Sphere) :
    amplitude D lapse z = (D.geometry.a z.2 z.1 : ℂ) := by
  exact congrArg Complex.ofReal (D.prepared.plus_fields z.2 z.1).1

theorem amp_withA (z : Space × Sphere) :
    amplitude D (withA W) z = amplitude D W z * (D.geometry.a z.2 z.1 : ℂ) := by
  rw [← amp_lapse]
  exact Complex.ofReal_mul _ _

theorem amp_withρ (z : Space × Sphere) :
    amplitude D (withρ W) z = amplitude D W z * (rho D.g z.1 : ℂ) :=
  Complex.ofReal_mul _ _

def pack (P : Parameters) (W : Word) :=
  max (cost P W) (cost P (withA W))

def profileCost (P : Parameters) (W : Word) :=
  max (max (cost P one) (cost P lapse)) (max (pack P W) (pack P (withρ W)))

theorem profile_one (P : Parameters) (W : Word) : 1 ≤ profileCost P W :=
  (cost_one P one).trans ((le_max_left ..).trans (le_max_left ..))

def K (P : Parameters) (W : Word) (B c : ℝ) :=
  CapSupply.scalarCost P B c * profileCost P W

theorem K_one (P : Parameters) (W : Word) (B c : ℝ) : 1 ≤ K P W B c :=
  one_le_mul_of_one_le_of_one_le (CapSupply.scalarCost_one ..) (profile_one ..)

variable {A : Caps} (s : Side A)

theorem scale_output {G H : Amplitude} (t : Space → ℝ)
    (he : ∀ z, G z = (t z.1 : ℂ) * H z) (f : s.inputs) (x : Space) :
    CompactPair.output s D.geometry G f x =
      (t x : ℂ) * CompactPair.output s D.geometry H f x := by
  simp only [CompactPair.output,Side.T,Pi.smul_apply,Complex.real_smul]
  rw [mul_left_comm,← integral_const_mul (t x : ℂ)]
  apply congrArg ((normalization : ℂ) * ·)
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  dsimp only
  unfold ScalarAssembly.ray
  split
  · rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun r => ?_
    simp only [ScalarAssembly.rayKernel,Bounds.kernel,he,Complex.real_smul,smul_eq_mul]
    split <;> ring
  exact (mul_zero _).symm

theorem cap_mono {V : Word} (hv : cost P V ≤ profileCost P W) :
    s.CapBound D.geometry normalization (K P W A.C₀ A.c * V.V ε) (amplitude D V) := by
  intro f
  refine (side_cap D V s f).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [K,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (zero_le_one.trans (CapSupply.scalarCost_one ..))) (pos D V).le

theorem cap_one : s.C1 D.geometry normalization (K P W A.C₀ A.c) := by
  intro j hj
  interval_cases j
  · have hh := cap_mono D W s (V := one) ((le_max_left ..).trans (le_max_left ..))
    rw [show one.V ε = 1 by simp [one,Word.V,Bounds.V],mul_one] at hh
    simpa only [pow_zero] using! (show s.CapBound D.geometry normalization (K P W A.C₀ A.c)
      (fun _ => 1) from by
        rw [show (fun _ : Space × Sphere => (1:ℂ)) = amplitude D one from
          funext fun _ => Complex.ofReal_one.symm]
        exact hh)
  have hh := cap_mono D W s (V := lapse) ((le_max_right ..).trans (le_max_left ..))
  rw [show lapse.V ε = 1 by simp [lapse,Word.V,Bounds.V],mul_one,funext (amp_lapse D)] at hh
  simpa only [pow_one] using! hh

def E (P : Parameters) (W : Word) (ε : ℝ) := profileCost P W * ε / W.V ε

include D in
theorem E_le : E P W ε ≤ profileCost P W :=
  (div_le_iff₀ (pos D W)).mpr
    (mul_le_mul_of_nonneg_left (W.size D.small).1 (zero_le_one.trans (profile_one P W)))

structure Bundle {P : Parameters} {ε : ℝ} (D : Input P ε) (W V : Word) where
  b : Symbol D.geometry.R₀
  smooth : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ b.value
  value : ∀ z, b.value z = (↑((W.V ε)⁻¹) : ℂ) * amplitude D V z
  first : S1 D.geometry b (profileCost P W)
  third : S3 D.geometry b (E P W ε)
  test : ∀ {A : Caps} (s : Side A), S2 D.geometry b (profileCost P W)
    normalization (K P W A.C₀ A.c) s

end Curvature.Initial.FarPacket
