import Curvature.Optical.Alignment.Gradients.Blocks
import Curvature.Optical.Alignment.Multipliers

/-!
# Scalar and covector coefficients on a leaf

The bounds of Lemma `st:fd115-3:multipliers` for the coefficients of the component gradients. A
function on a leaf is a tensor without slots, whose covariant derivative has the derivatives in the
frame as components. For a covector field the entry of the cut list is the product of the cutoff
with the value on one frame vector.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space)
open AngularCutoff.Translated (graphConstant)
open Sharp.Frame (Leaf Regular Word components spatialGradient)
open Sobolev (classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S : ℝ}

/-- A function on the plane as a field of tensors without slots. -/
def slotless (f : R₂ → ℝ) (y : R₂) : Tensor R₂ 0 0 :=
  (Tensor.components Sharp.Frame.basis 0 0).symm fun _ => f y

theorem slotless_list (L : Leaf K) (f : R₂ → ℝ) (y : R₂) (w : Word (0+0)) :
    L.list (slotless f) y w = f y :=
  components_along (V := R₂) (ContinuousMultilinearMap.constOfIsEmpty ℝ _ (f y))
    (ContinuousLinearMap.id ℝ R₂) (L.e y) w

local instance : IsEmpty (Fin (0+0)) := inferInstanceAs (IsEmpty (Fin 0))
local instance : Unique (Word (0+0)) := inferInstanceAs (Unique (Fin 0 → Fin 2))

theorem slotless_regular (L : Leaf K) {f : R₂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Regular (slotless f) :=
  (L.smooth_iff _).mpr <| (contDiff_piLp 2).mpr fun w => by
    simp only [slotless_list]
    exact hf

/-- The covariant derivative of a function has its frame derivatives as components. -/
theorem slotless_gradient (L : Leaf K) {f : R₂ → ℝ} (hf : ContDiff ℝ ∞ f) (y : R₂) :
    ‖L.list (spatialGradient L.P (slotless f)) y‖ =
      √(∑ a, fderiv ℝ f y (L.e y a) ^ 2) := by
  have hF := slotless_regular L hf
  have hd := (((L.smooth_iff _).mp hF).differentiable (by simp) y).hasFDerivAt
  have h₀ (v : R₂) (w : Word (0+0)) : L.derivative (L.list (slotless f)) y v w =
      fderiv ℝ f y v := by
    have h := ((EuclideanSpace.proj w : Sharp.Frame.ListSpace (0+0) →L[ℝ] ℝ).hasFDerivAt.comp y
      hd).fderiv
    have he : (EuclideanSpace.proj w : Sharp.Frame.ListSpace (0+0) →L[ℝ] ℝ) ∘
        L.list (slotless f) = f := funext fun y => slotless_list L f y w
    rw [he] at h
    have h₂ := L.component_identity hF y v w
    have h₃ := congrArg (fun z : Sharp.Frame.ListSpace (0+0) => z w) (L.spatial_apply hF y v)
    refine h₃.symm.trans (Eq.trans ?_ (h₂.symm.trans (DFunLike.congr_fun h v).symm))
    exact ((congrArg _ (Fintype.sum_empty _)).trans (add_zero _)).symm
  have h₁ (a : Fin 2) : ‖L.derivative (L.list (slotless f)) y (L.e y a)‖ ^ 2 =
      fderiv ℝ f y (L.e y a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_unique,Real.norm_eq_abs,sq_abs,h₀]
  rw [← Real.sqrt_sq (norm_nonneg (L.list (spatialGradient L.P (slotless f)) y)),
    derivative_rows L hF y]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => h₁ a)

variable (L : Leaf K) {X : ℝ → R₂ → Space} {J : ℝ → R₂ → ℝ} {x₀ : Space}
  {ϑ : ℕ → R₂ → ℝ} (H : GraphCutoffs K Λ S X J x₀ ϑ) {m : ℕ} (hm : m ≤ 3) {M₀ M₁ : ℝ}
include H hm

/-- The bounds of a cut scalar coefficient. -/
theorem scalar_entry {f : R₂ → ℝ} (hf : ContDiff ℝ ∞ f) (h₀ : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₁ : eLpNorm (fun y => √(∑ a, fderiv ℝ f y (L.e y a) ^ 2)) 2 volume ≤ ENNReal.ofReal M₁) :
    ContDiff ℝ 1 (fun y => ϑ m y * f y) ∧ eLpNorm (fun y => ϑ m y * f y) ⊤ volume +
      eLpNorm (classicalGradient fun y => ϑ m y * f y) 2 volume ≤
        ENNReal.ofReal (cutEntryCost K Λ 0 * (M₀+M₁)) := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (h₀ 0)
  have hB : leafBound L (slotless f) ≤ ENNReal.ofReal (M₀+M₁) := by
    rw [ENNReal.ofReal_add hM₀ hM₁]
    refine add_le_add (iSup_le fun y => ENNReal.ofReal_le_ofReal ?_)
      (le_trans (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun y => ?_))) h₁)
    · rw [EuclideanSpace.norm_eq,Fintype.sum_unique,slotless_list,Real.sqrt_sq (norm_nonneg _)]
      exact h₀ y
    · rw [slotless_gradient L hf,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h := cut_entry L H hm (slotless_regular L hf) (add_nonneg hM₀ hM₁) hB default
  have he : (fun y => (L.list (fun y => ϑ m y • slotless f y) y) default) =
      fun y => ϑ m y * f y := funext fun y => by
    have h₂ : L.list (fun y => ϑ m y • slotless f y) y = ϑ m y • L.list (slotless f) y :=
      map_smul (components (L.e y) 0 0) _ _
    rw [h₂,PiLp.smul_apply,slotless_list,smul_eq_mul]
  rw [he] at h
  exact ⟨h.1.of_le (by exact_mod_cast le_top),h.2.2⟩

/-- The bounds of the entries of a cut covector field. -/
theorem covector_entry {B : R₂ → Tensor R₂ 0 1} (hB : Regular B) (h₀ : ∀ y, ‖L.list B y‖ ≤ M₀)
    (hM₁ : 0 ≤ M₁)
    (h₁ : eLpNorm (L.list (spatialGradient L.P B)) 2 volume ≤ ENNReal.ofReal M₁) (b : Fin 2) :
    ContDiff ℝ 1 (fun y => ϑ m y * L.list B y fun _ => b) ∧
      eLpNorm (fun y => ϑ m y * L.list B y fun _ => b) ⊤ volume +
        eLpNorm (classicalGradient fun y => ϑ m y * L.list B y fun _ => b) 2 volume ≤
          ENNReal.ofReal (cutEntryCost K Λ 1 * (M₀+M₁)) := by
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h₀ 0)
  have hB' : leafBound L B ≤ ENNReal.ofReal (M₀+M₁) := by
    rw [ENNReal.ofReal_add hM₀ hM₁]
    exact add_le_add (iSup_le fun y => ENNReal.ofReal_le_ofReal (h₀ y)) h₁
  have h := cut_entry L H hm hB (add_nonneg hM₀ hM₁) hB' fun _ => b
  have he : (fun y => (L.list (fun y => ϑ m y • B y) y) fun _ => b) =
      fun y => ϑ m y * L.list B y fun _ => b := funext fun y => by
    have h₂ : L.list (fun y => ϑ m y • B y) y = ϑ m y • L.list B y :=
      map_smul (components (L.e y) 0 1) _ _
    rw [h₂,PiLp.smul_apply,smul_eq_mul]
  rw [he] at h
  exact ⟨h.1.of_le (by exact_mod_cast le_top),h.2.2⟩

end Curvature.Optical.Alignment
