import Curvature.Sharp.Frame.Components
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Products of component lists on the screen

For Lemmas `st:fd115-3:shear-equation`, `st:fd115-3:shear` and `st:fd115-3:gradients`. In the
parallel frame of a face the contractions and products of screen tensors are fixed bilinear maps
of the component lists. This module records those of the equation of the differentiated shear.
-/

open Finset
open scoped Topology
noncomputable section

namespace Curvature.Optical.Alignment.ScreenLists

open Function (update)
open Sharp.Frame (ListSpace Word)

variable (w z k : ListSpace 1) (χ C : ListSpace 2) (P : ListSpace 3)

private def hookFun (w : ListSpace 1) (P : ListSpace 3) : ListSpace 2 :=
  WithLp.toLp 2 fun J => ∑ a, w ![a] * P ![a,J 0,J 1]

private def twistFun (w z : ListSpace 1) : ListSpace 2 :=
  WithLp.toLp 2 fun J => 2 * (w ![J 0] * z ![J 1] + z ![J 0] * w ![J 1] -
    if J 0 = J 1 then ∑ a, z ![a] * w ![a] else 0)

private def slotFun (χ : ListSpace 2) (z : ListSpace 1) : ListSpace 1 :=
  WithLp.toLp 2 fun J => ∑ a, χ ![J 0,a] * z ![a]

private def composeFun (C χ : ListSpace 2) : ListSpace 2 :=
  WithLp.toLp 2 fun J => ∑ a, C ![J 0,a] * χ ![a,J 1]

private def tensorFun (k : ListSpace 1) (χ : ListSpace 2) : ListSpace 3 :=
  WithLp.toLp 2 fun J => k ![J 0] * χ ![J 1,J 2]

private def bendFun (w : ListSpace 1) (P : ListSpace 3) : ListSpace 2 :=
  WithLp.toLp 2 fun J => ∑ a, ((w ![J 0] * P ![a,a,J 1] - w ![a] * P ![J 0,a,J 1]) +
    (w ![J 1] * P ![a,J 0,a] - w ![a] * P ![J 1,J 0,a]))

/-- The contraction `W ⌟ P` in the first slot. -/
def hook : ListSpace 1 →L[ℝ] ListSpace 3 →L[ℝ] ListSpace 2 :=
  IsBilinearMap.toContinuousBilinearMap (f := hookFun) (𝕜 := ℝ) (by
    constructor <;> intros <;> ext J <;> simp [hookFun,Fin.sum_univ_two] <;> ring)

/-- The operation `𝒯(W,Z) = 2(W♭⊗Z + Z⊗W♭ - Z(W)γ)`. -/
def twist : ListSpace 1 →L[ℝ] ListSpace 1 →L[ℝ] ListSpace 2 :=
  IsBilinearMap.toContinuousBilinearMap (f := twistFun) (𝕜 := ℝ) (by
    constructor <;> intros <;> ext J <;> simp only [twistFun,Fin.sum_univ_two,PiLp.add_apply,
      PiLp.smul_apply,smul_eq_mul] <;> split_ifs <;> ring)

/-- The contraction `χ·Z` of the last slot. -/
def slot : ListSpace 2 →L[ℝ] ListSpace 1 →L[ℝ] ListSpace 1 :=
  IsBilinearMap.toContinuousBilinearMap (f := slotFun) (𝕜 := ℝ) (by
    constructor <;> intros <;> ext J <;> simp [slotFun,Fin.sum_univ_two] <;> ring)

/-- The composition `Cχ` of two forms. -/
def compose : ListSpace 2 →L[ℝ] ListSpace 2 →L[ℝ] ListSpace 2 :=
  IsBilinearMap.toContinuousBilinearMap (f := composeFun) (𝕜 := ℝ) (by
    constructor <;> intros <;> ext J <;> simp [composeFun,Fin.sum_univ_two] <;> ring)

/-- The tensor product `κ̄⊗χ`. -/
def tensor : ListSpace 1 →L[ℝ] ListSpace 2 →L[ℝ] ListSpace 3 :=
  IsBilinearMap.toContinuousBilinearMap (f := tensorFun) (𝕜 := ℝ) (by
    constructor <;> intros <;> ext J <;> simp [tensorFun] <;> ring)

/-- The map with `𝒥_{W,U}F = bend W (U⊗F)`. -/
def bend : ListSpace 1 →L[ℝ] ListSpace 3 →L[ℝ] ListSpace 2 :=
  IsBilinearMap.toContinuousBilinearMap (f := bendFun) (𝕜 := ℝ) (by
    constructor <;> intros <;> ext J <;> simp [bendFun,Fin.sum_univ_two] <;> ring)

theorem hook_apply (J : Word 2) : hook w P J = ∑ a, w ![a] * P ![a,J 0,J 1] := rfl

theorem twist_apply (J : Word 2) : twist w z J = 2 * (w ![J 0] * z ![J 1] + z ![J 0] * w ![J 1] -
    if J 0 = J 1 then ∑ a, z ![a] * w ![a] else 0) := rfl

theorem slot_apply (J : Word 1) : slot χ z J = ∑ a, χ ![J 0,a] * z ![a] := rfl

theorem compose_apply (J : Word 2) : compose C χ J = ∑ a, C ![J 0,a] * χ ![a,J 1] := rfl

theorem tensor_apply (J : Word 3) : tensor k χ J = k ![J 0] * χ ![J 1,J 2] := rfl

/-- The value `Z(W)` of a covector. -/
def value (z w : ListSpace 1) : ℝ := ∑ a, z ![a] * w ![a]

/-- The operation `𝒥_{W,U}F`, which acts in each slot `a` by the matrix `W_aU^c - U_aW^c`. -/
def turn (w k : ListSpace 1) (F : ListSpace 2) : ListSpace 2 := WithLp.toLp 2 fun J =>
  ∑ a, ∑ c, (w ![J a] * k ![c] - k ![J a] * w ![c]) * F (update J a c)

theorem word_two (J : Word 2) : ![J 0,J 1] = J := by
  funext i
  fin_cases i <;> rfl

theorem turn_apply (J : Word 2) : turn w k χ J =
    ∑ c, (w ![J 0] * k ![c] - k ![J 0] * w ![c]) * χ ![c,J 1] +
      ∑ c, (w ![J 1] * k ![c] - k ![J 1] * w ![c]) * χ ![J 0,c] := by
  have h₀ (c : Fin 2) : update J 0 c = ![c,J 1] := by
    funext i
    fin_cases i <;> rfl
  have h₁ (c : Fin 2) : update J 1 c = ![J 0,c] := by
    funext i
    fin_cases i <;> rfl
  change ∑ a, ∑ c, (w ![J a] * k ![c] - k ![J a] * w ![c]) * χ (update J a c) = _
  rw [Fin.sum_univ_two]
  simp only [h₀,h₁]

theorem bend_tensor : bend w (tensor k χ) = turn w k χ := by
  ext J
  rw [turn_apply]
  change ∑ a, ((w ![J 0] * (k ![a] * χ ![a,J 1]) - w ![a] * (k ![J 0] * χ ![a,J 1])) +
    (w ![J 1] * (k ![a] * χ ![J 0,a]) - w ![a] * (k ![J 1] * χ ![J 0,a]))) = _
  simp only [Fin.sum_univ_two]
  ring

theorem hook_tensor : hook w (tensor k χ) = value k w • χ := by
  ext J
  change ∑ a, w ![a] * (k ![a] * χ ![J 0,J 1]) = (∑ a, k ![a] * w ![a]) * χ J
  rw [word_two]
  simp only [Fin.sum_univ_two]
  ring

/-- The right side of the equation of `C_v`. The lists `w,z,k,χ,C` are those of
`W♭,ζ,κ̄,χ,C_v`, the lists `z',P'` those of the time derivatives of ζ and `P_χ`. -/
def shearRate (n d : ℝ) (w z k z' : ListSpace 1) (χ C : ListSpace 2) (P' G : ListSpace 3) :
    ListSpace 2 :=
  -hook w P' + twist w z' - hook w G + twist (n • w) (slot χ (z + k)) -
    (2 * value k (n • w)) • χ - turn (n • w) k χ -
      n • (compose C χ + compose χ C + d • C)

/-- The same right side by bilinear maps of the list `nW`. -/
theorem shearRate_eq (n d : ℝ) (w z k z' : ListSpace 1) (χ C : ListSpace 2) (P' G : ListSpace 3) :
    shearRate n d w z k z' χ C P' G = -hook w P' + twist w z' - hook w G +
      twist (n • w) (slot χ (z + k)) - (2:ℝ) • hook (n • w) (tensor k χ) -
        bend (n • w) (tensor k χ) - n • (compose C χ + compose χ C + d • C) := by
  rw [shearRate,hook_tensor,bend_tensor,mul_smul]

end Curvature.Optical.Alignment.ScreenLists
