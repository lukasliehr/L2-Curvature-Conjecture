import Curvature.Optical.Alignment.Gradients.CapField
import Curvature.Optical.Alignment.Gradients.Constants
import Curvature.Optical.Alignment.ShearBound

/-!
# The localized component gradients on a single slice

Lemma `st:fd115-3:gradients` for `S = 0`. The fields of the slice are regarded as constant in time
on the unit interval. Then the estimate of the rows for the slab applies, and its value at one time
is the block norm of the slice.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant)
open Optical.AngularGeometry (frameLength frameLength_nonneg)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form)
open Planar.Bands (comparisonCost fixedRealFourier)
open ScreenEnergy (cap_traces capFactor capFactor_pos)
open Sharp (Cutoff)
open Sharp.Frame (Leaf ListSpace Regular Word spatialGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ}

/-- A field of finite half-order size on a leaf has a block bound and is bounded in `L²(dy)`. -/
theorem half_blocks (C : Cutoff) (L : Leaf K) {p q : ℕ} {F : R₂ → Tensor R₂ p q} {M : ℝ}
    (hF : Planar.fractional L (1/2) F ≤ ENNReal.ofReal M) :
    BlockBound C 1 (fun z => L.list F z.2)
      (ENNReal.ofReal (capFactor K (p+q)) * ENNReal.ofReal M) ∧ MemLp (L.list F) 2 volume ∧
    eLpNorm (L.list F) 2 volume ≤ ENNReal.ofReal (capFactor K (p+q)) * ENNReal.ofReal M := by
  obtain ⟨h,hb⟩ := cap_traces C L (hF.trans_lt ENNReal.ofReal_lt_top)
  have h₁ := hb.trans (mul_le_mul_right hF _)
  refine ⟨BlockBound.static h ((le_add_self.trans le_self_add).trans h₁),h,?_⟩
  rw [← Lp.enorm_toLp (f := L.list F) (hf := h)]
  exact (enorm_le_half _).trans ((le_self_add.trans le_self_add).trans h₁)

/-- The common block bound of the lists in the identity of the component gradient at `S = 0`. -/
def capListSize (K Λ : ℝ) : ℝ :=
  startCost K Λ * K + capFactor K 1 * K + capFactor K 2 * K + connectionConstant K Λ

/-- The block bound of the cut component gradient at `S = 0`. -/
def capGradientCost (K Λ : ℝ) : ℝ :=
  gradientCost (coefficientCost K Λ (capFactor K 2)) (capListSize K Λ)

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (x₀ : Space) {m : ℕ}
  {v : planeAt θ}

set_option quotPrecheck false in
local notation "𝔩" => D.leaf σ θ c
set_option quotPrecheck false in
local notation "𝔵" => D.capFace σ θ c
set_option quotPrecheck false in
local notation "𝔰" => capScreen (D.leaf σ θ c) (D.graph σ θ) c

include D in
theorem capFactor_nonneg (r : ℕ) : 0 ≤ capFactor K r :=
  (capFactor_pos (zero_lt_one.trans_le D.one) r).le

/-! ### The slices of the derivatives -/

theorem array_continuous :
    Continuous fun y : R₂ => √(∑ I, D.spatialArray I (𝔵 y) ^ 2) :=
  (continuous_finsetSum _ fun I _ => ((D.spatialArray_smooth I).continuous.comp
    (D.capFace_smooth σ θ c).continuous).pow 2).sqrt

/-- The connection array on a section in `L²(dy)`. -/
theorem array_slice : eLpNorm (fun y : R₂ => √(∑ I, D.spatialArray I (𝔵 y) ^ 2)) 2 volume ≤
    ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K*η)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have key := frame_trace (D.leafChart σ θ c) D.ortho D.spatialArray_smooth
    (D.norm_eq 2 D.spatialArray).symm.le (D.norm_eq 2 (D.d D.spatialArray)).symm.le
    (D.spatial.trans_lt ENNReal.ofReal_lt_top) c
  simp only [D.leafChart_point σ θ c] at key
  obtain ⟨hF,-,h⟩ := key
  rw [ENNReal.ofReal_mul (traceCost_nonneg _ (by positivity))]
  refine (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun y => ?_))).trans
    (h.trans (mul_le_mul_right D.spatial _))
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

/-- The sizes of the ordinary fields on a section. -/
theorem ordinary_half : capHalf 𝔩 (D.graph σ θ) c (D.chi σ θ) ≤ ENNReal.ofReal (K*η) ∧
    capHalf 𝔩 (D.graph σ θ) c (D.zeta σ θ) ≤ ENNReal.ofReal (K*η) ∧
    capHalf 𝔩 (D.graph σ θ) c (D.kappa σ θ) ≤ ENNReal.ofReal (K*η) ∧
    capHalf 𝔩 (D.graph σ θ) c (D.second σ θ) ≤ ENNReal.ofReal (K*η) := by
  have h := D.ordinary σ θ c
  have h₅ := le_self_add.trans h
  have h₄ := le_self_add.trans h₅
  have h₃ := le_self_add.trans h₄
  have h₂ := le_self_add.trans h₃
  exact ⟨le_self_add.trans h₂,le_add_self.trans h₂,le_add_self.trans h₃,le_add_self.trans h₅⟩

/-- A function bounded by the connection array and the second form of the sections. -/
theorem turn_slice (C : Cutoff) {h : R₂ → ℝ} (hh : ∀ y, |h y| ≤
    √(∑ I, D.spatialArray I (𝔵 y) ^ 2) +
      √(∑ a, ∑ b, D.bend σ θ (𝔵 y) (𝔰 y a) (𝔰 y b) ^ 2)) :
    eLpNorm h 2 volume ≤ ENNReal.ofReal (turnConstant K (capFactor K 2)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hη := D.range
  have hF := D.capFactor_nonneg 2
  obtain ⟨r₁,-,-,r₄⟩ := D.ordinary_half σ θ c
  have hs {G : Space → Space [×2]→L[ℝ] ℝ}
      (hG : capHalf 𝔩 (D.graph σ θ) c G ≤ ENNReal.ofReal (K*η)) :
      AEStronglyMeasurable (fun y => ‖(𝔩).list (capPlane (D.graph σ θ) c G) y‖) volume ∧
      eLpNorm (fun y => ‖(𝔩).list (capPlane (D.graph σ θ) c G) y‖) 2 volume ≤
        ENNReal.ofReal (capFactor K 2 * K) := by
    obtain ⟨-,h₁,h₂⟩ := half_blocks C 𝔩 (F := capPlane (D.graph σ θ) c G) hG
    refine ⟨h₁.1.norm,?_⟩
    rw [eLpNorm_norm]
    refine h₂.trans ?_
    rw [← ENNReal.ofReal_mul (D.capFactor_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hK hη.2) hF)
  obtain ⟨c₁,b₁⟩ := hs r₁
  obtain ⟨c₂,b₂⟩ := hs r₄
  have c₀ := D.array_continuous σ θ c
  have b₀ : eLpNorm (fun y : R₂ => √(∑ I, D.spatialArray I (𝔵 y) ^ 2)) 2 volume ≤
      ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K)) := by
    refine (D.array_slice σ θ c).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hη.2)
      (traceCost_nonneg _ (by positivity))
  have h₁ (y : R₂) : ‖h y‖ ≤ √(∑ I, D.spatialArray I (𝔵 y) ^ 2) +
      (‖(𝔩).list (capPlane (D.graph σ θ) c (D.chi σ θ)) y‖ +
        ‖(𝔩).list (capPlane (D.graph σ θ) c (D.second σ θ)) y‖) := by
    refine (hh y).trans (add_le_add le_rfl ((pair_add (fun a b => D.chi σ θ (𝔵 y)
      ![𝔰 y a,𝔰 y b]) fun a b => D.second σ θ (𝔵 y) ![𝔰 y a,𝔰 y b]).trans (le_of_eq ?_)))
    rw [← frameLength_pair,← frameLength_pair]
    exact congrArg₂ (· + ·) (capPlane_norm 𝔩 (D.graph σ θ) c (D.chi σ θ) y).symm
      (capPlane_norm 𝔩 (D.graph σ θ) c (D.second σ θ) y).symm
  refine (eLpNorm_mono_real h₁).trans ((eLpNorm_add_le c₀.aestronglyMeasurable
    (c₁.add c₂) (by norm_num)).trans ?_)
  refine (add_le_add b₀ ((eLpNorm_add_le c₁ c₂ (by norm_num)).trans
    (add_le_add b₁ b₂))).trans_eq ?_
  have h₂ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),turnConstant]
  congr 1
  ring

theorem leg_screen_le (i : Fin 3) (y : R₂) :
    ∑ b, form D.g (𝔵 y) (D.E i (𝔵 y)) (𝔰 y b) ^ 2 ≤ 1 := by
  refine (covector_bessel (D.ortho (𝔵 y)) ((D.phase σ).form_symm (𝔵 y))
    (D.form_nonneg (𝔵 y)) (D.screen_ortho σ θ c y) _).trans ?_
  rw [parseval_frame (g := form D.g (𝔵 y)) (E := fun i => D.E i (𝔵 y)) (D.ortho (𝔵 y)),
    D.ortho,if_pos rfl]

/-! ### The cut coefficients -/

section Coefficients
variable (hm : m ≤ 3)
include hm

/-- A cut scalar on the section is a multiplier. -/
theorem scalar_coefficient {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {M₀ M₁ : ℝ}
    (h₀ : ∀ x, |f x| ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₁ : eLpNorm (fun y => √(∑ a, fderiv ℝ f (𝔵 y) (𝔰 y a) ^ 2)) 2 volume ≤
      ENNReal.ofReal M₁) :
    SliceCoefficient 1 (fun z => D.cutoff σ θ c x₀ m z.2 * f (𝔵 z.2))
      (cutEntryCost K Λ 0 * (M₀+M₁)) := by
  have hd (y w : R₂) : fderiv ℝ (f ∘ 𝔵) y w =
      fderiv ℝ f (𝔵 y) (fderiv ℝ (D.graph σ θ) (c,y) (0,w)) := by
    rw [fderiv_comp y (hf.differentiable (by simp) _)
      ((D.capFace_smooth σ θ c).differentiable (by simp) y),ContinuousLinearMap.comp_apply,
      D.capFace_deriv]
  have h := scalar_entry 𝔩 ((D.initial_face σ θ c).2.2.2 x₀).1 hm
    (hf.comp (D.capFace_smooth σ θ c)) (fun y => h₀ _) hM₁ (by simpa only [hd,capScreen] using h₁)
  exact SliceCoefficient.static h.1 h.2

/-- A component of a cut covector field on the section is a multiplier. -/
theorem covector_coefficient {Y : Space → Space} (hY : ContDiff ℝ ∞ Y) {M₀ M₁ : ℝ}
    (h₀ : ∀ y, ‖(𝔩).list (D.faceFlat σ θ c Y) y‖ ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₁ : eLpNorm ((𝔩).list (spatialGradient (𝔩).P (D.faceFlat σ θ c Y))) 2 volume ≤
      ENNReal.ofReal M₁) (b : Fin 2) :
    SliceCoefficient 1 (fun z => D.cutoff σ θ c x₀ m z.2 *
      form D.g (𝔵 z.2) (Y (𝔵 z.2)) (𝔰 z.2 b)) (cutEntryCost K Λ 1 * (M₀+M₁)) := by
  have h := covector_entry 𝔩 ((D.initial_face σ θ c).2.2.2 x₀).1 hm
    (D.faceFlat_regular σ θ c hY) h₀ hM₁ h₁ b
  simp only [D.faceFlat_list] at h
  exact SliceCoefficient.static h.1 h.2

variable (C : Cutoff)
include C

theorem frame_coefficient (j : Fin 3) (b : Fin 2) : SliceCoefficient 1 (fun z =>
    D.cutoff σ θ c x₀ m z.2 * form D.g (𝔵 z.2) (D.E j (𝔵 z.2)) (𝔰 z.2 b))
      (coefficientCost K Λ (capFactor K 2)) := by
  have hN (y : R₂) := D.screenLeg_normal σ θ (𝔵 y) j
  have h₀ (y : R₂) (b : Fin 2) := D.screenLeg_pair σ θ (𝔵 y) j (D.screen_normal σ θ c y b)
  have h := D.covector_coefficient σ θ c x₀ hm (D.screenLeg_smooth σ θ j) (M₀ := 1)
    (fun y => ?_) (turnConstant_nonneg D.one (D.capFactor_nonneg 2))
    (le_trans (le_of_eq (eLpNorm_norm _).symm) (D.turn_slice σ θ c C fun y => ?_)) b
  · simp only [h₀] at h
    exact h.mono (coefficient_sizes D.one (D.capFactor_nonneg 2)
      (D.cutoff_bounds σ θ c x₀ hm).1).2.2.2.2
  · refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq,← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (D.leg_screen_le σ θ c j y)
    rw [Real.norm_eq_abs,sq_abs,D.faceFlat_list]
    exact congrArg (· ^ 2) (h₀ y b)
  · rw [abs_norm,D.faceFlat_rows σ θ c (D.screenLeg_smooth σ θ j) hN y]
    simp only [D.screenLeg_bend σ θ (𝔵 y) j (D.screen_normal σ θ c y _)
      (D.screen_normal σ θ c y _)]
    exact flat_rows_le (D.ortho (𝔵 y)) ((D.phase σ).form_symm (𝔵 y)) (D.form_nonneg (𝔵 y))
      (D.screen_ortho σ θ c y) (fun I => D.spatialArray I (𝔵 y)) j
        (D.normalComp_le σ θ (𝔵 y) j)

theorem unit_coefficient (i : Fin 3) : SliceCoefficient 1 (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.normalComp σ θ i (𝔵 z.2))
      (coefficientCost K Λ (capFactor K 2)) := by
  refine (D.scalar_coefficient σ θ c x₀ hm (D.normalComp_smooth σ θ i)
    (fun x => D.normalComp_le σ θ x i) (turnConstant_nonneg D.one (D.capFactor_nonneg 2))
    (D.turn_slice σ θ c C fun y => ?_)).mono (coefficient_sizes D.one (D.capFactor_nonneg 2)
      (D.cutoff_bounds σ θ c x₀ hm).1).2.2.1
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [D.normalComp_derivative σ θ c y i]
  exact normal_rows_le (D.ortho (𝔵 y)) ((D.phase σ).form_symm (𝔵 y)) (D.form_nonneg (𝔵 y))
    (D.screen_ortho σ θ c y) (fun I => D.spatialArray I (𝔵 y)) i
      (D.normal_unit_slice σ θ (𝔵 y)).le (D.leg_screen_le σ θ c i y)

omit C in
theorem comp_coefficient (hv : ‖v‖ = 1) (l : Fin 3) : SliceCoefficient 1 (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.comp σ θ v l (𝔵 z.2)) (coefficientCost K Λ (capFactor K 2)) := by
  have hK := componentConstant_nonneg D.one
  refine (D.scalar_coefficient σ θ c x₀ hm (D.comp_smooth σ θ v l)
    (fun x => (D.comp_abs_le σ θ x v l).trans (D.bounded σ θ v hv x)) hK
      (le_trans (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun y => ?_)))
        ((D.component_bound σ θ c hv l).trans (ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right hK D.range.2))))).mono
            (coefficient_sizes D.one (D.capFactor_nonneg 2)
              (D.cutoff_bounds σ θ c x₀ hm).1).2.1
  rw [capPlane_norm,frameLength_single]
  refine congrArg (fun r : ℝ => ‖√r‖) (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_)
  exact (congrArg (fderiv ℝ (D.comp σ θ v l) (𝔵 y))
    ((D.phase σ).proj_eq (𝔵 y) θ (D.screen_normal σ θ c y a))).symm

omit C in
theorem angular_coefficient (hv : ‖v‖ = 1) (b : Fin 2) : SliceCoefficient 1 (fun z =>
    D.cutoff σ θ c x₀ m z.2 * form D.g (𝔵 z.2) (D.W σ θ v (𝔵 z.2)) (𝔰 z.2 b))
      (coefficientCost K Λ (capFactor K 2)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  obtain ⟨h₁,h₀⟩ := D.normal_slice σ θ c v hv
  exact (D.covector_coefficient σ θ c x₀ hm (D.W_smooth σ θ v) h₀ hK (h₁.trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK D.range.2))) b).mono
      (coefficient_sizes D.one (D.capFactor_nonneg 2) (D.cutoff_bounds σ θ c x₀ hm).1).2.2.2.1

end Coefficients
end CapData
end Curvature.Optical.Alignment
