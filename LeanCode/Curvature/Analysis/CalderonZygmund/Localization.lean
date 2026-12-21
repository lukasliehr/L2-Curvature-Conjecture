import Curvature.Analysis.CalderonZygmund.Localization.Arrays
import Curvature.Analysis.CalderonZygmund.Localization.Spaces
import Curvature.Analysis.CalderonZygmund.Newton.Isometry
import Curvature.Analysis.CalderonZygmund.Strong

/-!
# Norms and thresholds for localization

Part 3, Definition 11.26 (`st:cz-b:setting`). Use the exact joint
Hessian norm at exponent two. The other exponents retain the joint
bound from the strong multiplier theorem.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

namespace Localization

def Cp (p : ℝ) : ℝ := if p = 2 then 1 else C p

@[simp] theorem Cp_two : Cp 2 = 1 := if_pos rfl

theorem Cp_ne_two {p : ℝ} (hp : p ≠ 2) : Cp p = 12 * b p ^ 2 := if_neg hp

theorem one_le_Cp (p : ℝ) : 1 ≤ Cp p := by
  by_cases hp : p = 2
  · rw [hp,Cp_two]
  · rw [Cp,if_neg hp]
    exact one_le_C p

def constant (p lam _Λ : ℝ) := lam⁻¹ * Cp p

def ε (p lam Λ : ℝ) := (2 * constant p lam Λ)⁻¹

theorem constant_pos {lam : ℝ} (h : 0 < lam) (p Λ : ℝ) : 0 < constant p lam Λ :=
  mul_pos (inv_pos.mpr h) (zero_lt_one.trans_le (one_le_Cp p))

theorem ε_pos {lam : ℝ} (h : 0 < lam) (p Λ : ℝ) : 0 < ε p lam Λ :=
  inv_pos.mpr (mul_pos (by norm_num) (constant_pos h _ _))

theorem ε_eq {lam : ℝ} (h : 0 < lam) (p Λ : ℝ) :
    2 * constant p lam Λ * ε p lam Λ = 1 :=
  mul_inv_cancel₀ (mul_pos (by norm_num) (constant_pos h _ _)).ne'

theorem exact_two [Fact (1 ≤ ENNReal.ofReal 2)] (hp : 1 < (2:ℝ)) (f : LP 2) :
    eLpNorm (pack (fun i j => Tlp hp i j f)) (ENNReal.ofReal 2) volume = ‖f‖ₑ := by
  have hm : MemLp (f : X → ℂ) 2 volume := by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp f
  let g : L2 := hm.toLp f
  have he : pack (fun i j => Tlp hp i j f) =ᵐ[volume] pack (fun i j => T i j g) := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      Tlp_ae hp i j f g hm.coeFn_toLp.symm] with x hx
    exact PiLp.ext fun k => hx k.1 k.2
  have hex {E : Type} [NormedAddCommGroup E] (u : X → E) :
      eLpNorm u (ENNReal.ofReal 2) volume = eLpNorm u 2 volume := by rw [ENNReal.ofReal_ofNat]
  rw [eLpNorm_congr_ae he,hex,T_array_isometry]
  change ‖hm.toLp _‖ₑ = _
  rw [Lp.enorm_toLp,Lp.enorm_def,hex]

theorem hessian_bound {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : LP p) :
    eLpNorm (pack (fun i j => Tlp hp i j f)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Cp p) * ‖f‖ₑ := by
  by_cases he : p = 2
  · subst p
    rw [exact_two hp f,Cp_two,ENNReal.ofReal_one,one_mul]
  · rw [Cp,if_neg he]
    exact Tlp_bound hp f

end Localization
end Curvature.Elliptic.CZ
