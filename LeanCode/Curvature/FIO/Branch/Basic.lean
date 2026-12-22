import Curvature.Initial.Bounds.Integral
import Curvature.Initial.PhaseExponential
import Mathlib.Data.PNat.Basic

/-!
# Scalar phases with a smooth upper frequency cutoff

Definition 26.2 (`st:fio-b:homogeneous-setting`). Both signs use one
compact set and one cutoff. A finite scale is a positive integer,
and top is the uncut branch. The two suprema below use Euclidean
operator norms and are proved finite on the stated data.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch
open Angular (Sphere)
open Initial.Differentiate (unit)

abbrev Sign := Angular.Frequency.Sign
abbrev Scale := WithTop ℕ+
abbrev Profile := X × Sphere → ℝ
abbrev Forms := X →L[ℝ] X →L[ℝ] ℝ

def homogeneous (p : Profile) (x ξ : X) := ‖ξ‖ * p (x,unit ξ)

def deviation (p : Profile) (x ξ : X) := homogeneous p x ξ - ⟪x,ξ⟫

/-- The order of slots is frequency, then space. -/
def mixed (W : X → X → ℝ) (x ξ : X) : Forms :=
  fderiv ℝ (fun η => fderiv ℝ (fun y => W y η) x) ξ

def profileNorm (p : Sign → Profile) :=
  sSup {a : ℝ | ∃ (σ : Sign) (x ξ : X), ξ ≠ 0 ∧ a = ‖mixed (deviation (p σ)) x ξ‖}

def cutoffNorm (ρ : X → ℝ) := sSup (range (fun ξ => ‖ξ‖ * ‖fderiv ℝ ρ ξ‖))

structure Data where
  K : Set X
  compact : IsCompact K
  p : Sign → Profile
  smooth : ∀ σ, ContMDiff (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (p σ)
  exterior : ∀ σ, ∀ x ∉ K, ∀ w : Sphere, p σ (x,w) = ⟪x,w.val⟫
  ρ : X → ℝ
  smooth_ρ : ContDiff ℝ ∞ ρ
  radial : ∀ ξ ζ, ‖ξ‖ = ‖ζ‖ → ρ ξ = ρ ζ
  range_ρ : ∀ ξ, ρ ξ ∈ Icc (0:ℝ) 1
  low : ∀ ξ, ‖ξ‖ ≤ 1 → ρ ξ = 0
  high : ∀ ξ, 2 ≤ ‖ξ‖ → ρ ξ = 1
  small : (1 + cutoffNorm ρ) * profileNorm p < 1/2

namespace Data
variable (d : Data) (σ : Sign) (N : Scale)

def κ₀ := profileNorm d.p
def mρ := cutoffNorm d.ρ
def κ := (1 + d.mρ) * d.κ₀

theorem κ_lt : d.κ < 1/2 := d.small

def φ := homogeneous (d.p σ)
def W := deviation (d.p σ)

def τ (N : Scale) (ξ : X) : ℝ :=
  WithTop.recTopCoe (1:ℝ) (fun n : ℕ+ => 1 - d.ρ ((n:ℝ)⁻¹ • ξ)) N

def V (x ξ : X) := d.τ N ξ * d.W σ x ξ

def Φ (x ξ : X) := ⟪x,ξ⟫ + d.V σ N x ξ

def Y (ξ x : X) := (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (d.Φ σ N x) ξ)

@[simp] theorem τ_top (ξ : X) : d.τ ⊤ ξ = 1 := rfl
theorem τ_coe (n : ℕ+) (ξ : X) : d.τ n ξ = 1 - d.ρ ((n:ℝ)⁻¹ • ξ) := rfl

theorem scale_pos (n : ℕ+) : 0 < (n:ℝ) := Nat.cast_pos.mpr n.pos

theorem smooth_τ (N : Scale) : ContDiff ℝ ∞ (d.τ N) := by
  induction N using WithTop.recTopCoe with
  | top => exact contDiff_const
  | coe n =>
    exact contDiff_const.sub (d.smooth_ρ.comp (by fun_prop : ContDiff ℝ ∞ (fun ξ : X => (n:ℝ)⁻¹ • ξ)))

theorem τ_mem (ξ : X) : d.τ N ξ ∈ Icc (0:ℝ) 1 := by
  induction N using WithTop.recTopCoe with
  | top => exact ⟨zero_le_one,le_rfl⟩
  | coe n =>
    rw [τ_coe]
    exact ⟨sub_nonneg.mpr (d.range_ρ _).2,sub_le_self _ (d.range_ρ _).1⟩

theorem τ_low (n : ℕ+) {ξ : X} (hξ : ‖ξ‖ ≤ (n:ℝ)) : d.τ n ξ = 1 := by
  rw [τ_coe,d.low,sub_zero]
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (scale_pos n)).le,
    inv_mul_le_iff₀ (scale_pos n),mul_one]
  exact hξ

theorem τ_high (n : ℕ+) {ξ : X} (hξ : 2*(n:ℝ) ≤ ‖ξ‖) : d.τ n ξ = 0 := by
  rw [τ_coe,d.high,sub_self]
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (scale_pos n)).le,
    le_inv_mul_iff₀ (scale_pos n),mul_comm]
  exact hξ

theorem Φ_eq (x ξ : X) :
    d.Φ σ N x ξ = ⟪x,ξ⟫ + d.τ N ξ * (d.φ σ x ξ - ⟪x,ξ⟫) := rfl

@[simp] theorem Φ_top (x ξ : X) : d.Φ σ ⊤ x ξ = d.φ σ x ξ := by
  rw [Φ_eq,τ_top,one_mul,add_sub_cancel]

@[simp] theorem φ_zero (x : X) : d.φ σ x 0 = 0 := by simp [φ,homogeneous]

@[simp] theorem W_zero (x : X) : d.W σ x 0 = 0 := by simp [W,deviation,homogeneous]

@[simp] theorem V_zero (x : X) : d.V σ N x 0 = 0 := by simp [V]

@[simp] theorem Φ_zero (x : X) : d.Φ σ N x 0 = 0 := by simp [Φ]

theorem Φ_low (n : ℕ+) (x : X) {ξ : X} (hξ : ‖ξ‖ ≤ (n:ℝ)) :
    d.Φ σ n x ξ = d.Φ σ ⊤ x ξ := by rw [Φ_eq,Φ_eq,τ_low d n hξ,τ_top]

theorem Φ_high (n : ℕ+) (x : X) {ξ : X} (hξ : 2*(n:ℝ) ≤ ‖ξ‖) :
    d.Φ σ n x ξ = ⟪x,ξ⟫ := by rw [Φ_eq,τ_high d n hξ,zero_mul,add_zero]

theorem φ_exterior {x : X} (hx : x ∉ d.K) (ξ : X) : d.φ σ x ξ = ⟪x,ξ⟫ := by
  by_cases h : ξ = 0
  · simp [h]
  rw [φ,homogeneous,d.exterior σ x hx,Initial.Differentiate.unit_apply h,real_inner_smul_right,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr h)]

theorem W_exterior {x : X} (hx : x ∉ d.K) (ξ : X) : d.W σ x ξ = 0 :=
  sub_eq_zero.mpr (d.φ_exterior σ hx ξ)

theorem Φ_exterior {x : X} (hx : x ∉ d.K) (ξ : X) : d.Φ σ N x ξ = ⟪x,ξ⟫ := by
  rw [Φ,V,W_exterior d σ hx, mul_zero,add_zero]

end Data
end Curvature.FIO.Branch
