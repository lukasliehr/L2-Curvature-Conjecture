import Curvature.Optical.Alignment.Gradients.CapBound

/-!
# The norms of the cut component gradient on a single slice

Lemma `st:fd115-3:gradients` for `S = 0`: the block norm and the Besov norm of `ϑ_md_Pw_i` on the
section are at most `Cη`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form)
open Planar.Bands (comparisonCost fixedRealFourier)
open ScreenEnergy (capFactor)
open Sharp (Cutoff)
open Sharp.Frame (ListSpace Word)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ}

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (x₀ : Space) {m : ℕ}
  {v : planeAt θ}

set_option quotPrecheck false in
local notation "𝔩" => D.leaf σ θ c
set_option quotPrecheck false in
local notation "𝔵" => D.capFace σ θ c
set_option quotPrecheck false in
local notation "𝔰" => capScreen (D.leaf σ θ c) (D.graph σ θ) c

/-- The cut component gradient `ϑ_md_Pw_i` on the initial section. -/
def cutGradient (m : ℕ) (v : planeAt θ) (i : Fin 3) (y : R₂) : Tensor R₂ 0 1 :=
  D.cutoff σ θ c x₀ m y • capPlane (D.graph σ θ) c (D.compD σ θ v i) y

theorem capPlane_one (F : Space → Space [×1]→L[ℝ] ℝ) (y : R₂) (w : Word (0+1)) :
    (𝔩).list (capPlane (D.graph σ θ) c F) y w = F (𝔵 y) ![𝔰 y (w 0)] :=
  (components_along (F (D.graph σ θ (c,y)))
    ((fderiv ℝ (D.graph σ θ) (c,y)).comp (ContinuousLinearMap.inr ℝ ℝ R₂)) ((𝔩).e y) w).trans
      (congrArg (F (𝔵 y)) (funext fun i => by fin_cases i; rfl))

theorem capPlane_two (F : Space → Space [×2]→L[ℝ] ℝ) (y : R₂) (w : Word (0+2)) :
    (𝔩).list (capPlane (D.graph σ θ) c F) y w = F (𝔵 y) ![𝔰 y (w 0),𝔰 y (w 1)] :=
  (components_along (F (D.graph σ θ (c,y)))
    ((fderiv ℝ (D.graph σ θ) (c,y)).comp (ContinuousLinearMap.inr ℝ ℝ R₂)) ((𝔩).e y) w).trans
      (congrArg (F (𝔵 y)) (funext fun i => by fin_cases i <;> rfl))

/-- The list of a cut field. -/
theorem cut_plane {k : ℕ} (F : Space → Space [×k]→L[ℝ] ℝ) (y : R₂) (w : Word (0+k)) :
    (𝔩).list (fun y => D.cutoff σ θ c x₀ m y • capPlane (D.graph σ θ) c F y) y w =
      D.cutoff σ θ c x₀ m y * (𝔩).list (capPlane (D.graph σ θ) c F) y w :=
  congrArg (fun h : ListSpace (0+k) => h w)
    (map_smul (Sharp.Frame.components ((𝔩).e y) 0 k) (D.cutoff σ θ c x₀ m y) _)

/-! ### The lists -/

include D σ θ c x₀ in
theorem listSize_bounds : startCost K Λ * K ≤ capListSize K Λ ∧
    capFactor K 1 * K ≤ capListSize K Λ ∧ capFactor K 2 * K ≤ capListSize K Λ ∧
      connectionConstant K Λ ≤ capListSize K Λ := by
  have hK := zero_lt_one.trans_le D.one
  have h₁ := mul_nonneg (startCost_nonneg hK
    (D.cutoff_bounds σ θ c x₀ (m := 0) (by norm_num)).1) hK.le
  have h₂ := mul_nonneg (D.capFactor_nonneg 1) hK.le
  have h₃ := mul_nonneg (D.capFactor_nonneg 2) hK.le
  have h₄ := (arrayConstant_nonneg D.one D.one_ratio).trans (arrayConstant_le D.one D.one_ratio)
  unfold capListSize
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

include D in
theorem list_le {a : ℝ} (h : a ≤ capListSize K Λ) :
    ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (capListSize K Λ * η) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h D.range.1)

variable (C : Cutoff)

/-- The ordinary fields with one slot. -/
theorem ordinary_one {F : Space → Space [×1]→L[ℝ] ℝ}
    (hF : capHalf 𝔩 (D.graph σ θ) c F ≤ ENNReal.ofReal (K*η)) (a : Fin 2) :
    BlockBound C 1 (fun z => F (𝔵 z.2) ![𝔰 z.2 a]) (ENNReal.ofReal (capListSize K Λ * η)) := by
  have h := (half_blocks C 𝔩 (F := capPlane (D.graph σ θ) c F) hF).1.entry fun _ => a
  refine (h.congr fun t _ y => (D.capPlane_one σ θ c F y fun _ => a).symm).mono ?_
  rw [← ENNReal.ofReal_mul (D.capFactor_nonneg _),← mul_assoc]
  exact D.list_le (D.listSize_bounds σ θ c 0).2.1

/-- The ordinary fields with two slots. -/
theorem ordinary_two {F : Space → Space [×2]→L[ℝ] ℝ}
    (hF : capHalf 𝔩 (D.graph σ θ) c F ≤ ENNReal.ofReal (K*η)) (a b : Fin 2) :
    BlockBound C 1 (fun z => F (𝔵 z.2) ![𝔰 z.2 a,𝔰 z.2 b])
      (ENNReal.ofReal (capListSize K Λ * η)) := by
  have h := (half_blocks C 𝔩 (F := capPlane (D.graph σ θ) c F) hF).1.entry ![a,b]
  refine (h.congr fun t _ y => (D.capPlane_two σ θ c F y ![a,b]).symm).mono ?_
  rw [← ENNReal.ofReal_mul (D.capFactor_nonneg _),← mul_assoc]
  exact D.list_le (D.listSize_bounds σ θ c 0).2.2.1

/-- The entries of the connection arrays. -/
theorem array_blocks (I : Fin 3 × Fin 3 × Fin 3) : BlockBound C 1
    (fun z => D.spatialArray I (𝔵 z.2)) (ENNReal.ofReal (capListSize K Λ * η)) := by
  obtain ⟨hF,h,-⟩ := (D.connections σ θ c 0 C).1 I.1
  exact ((BlockBound.static hF h).entry I.2).mono (D.list_le (D.listSize_bounds σ θ c 0).2.2.2)

variable (hv : ‖v‖ = 1)
include hv

/-- The cut shear. -/
theorem shear_blocks (p : Heat.Profiles) (hm : m ≤ 3) (a b : Fin 2) : BlockBound C 1 (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.shear σ θ v (𝔵 z.2) ![𝔰 z.2 a,𝔰 z.2 b])
      (ENNReal.ofReal (capListSize K Λ * η)) := by
  obtain ⟨hF,h,-⟩ := D.cutShear_bounds σ θ c x₀ C p hv hm
  rw [← mul_assoc] at h
  refine (((BlockBound.static hF h).entry ![a,b]).congr fun t _ y => ?_).mono
    (D.list_le (D.listSize_bounds σ θ c x₀).1)
  exact ((D.cut_plane σ θ c x₀ (D.shear σ θ v) y ![a,b]).trans
    (congrArg (D.cutoff σ θ c x₀ m y * ·) (D.capPlane_two σ θ c (D.shear σ θ v) y ![a,b]))).symm

/-! ### The component gradient -/

/-- One entry of the cut component gradient. -/
theorem gradient_row (p : Heat.Profiles) (hm : m ≤ 2) (i : Fin 3) (a : Fin 2) :
    BlockBound C 1 (fun z =>
      D.cutoff σ θ c x₀ m z.2 * D.compD σ θ v i (𝔵 z.2) ![𝔰 z.2 a])
        (18 * (ENNReal.ofReal (rowFactor (coefficientCost K Λ (capFactor K 2))) *
          ENNReal.ofReal (capListSize K Λ * η))) := by
  have hm₀ : m ≤ 3 := hm.trans (by norm_num)
  have hm₁ : m + 1 ≤ 3 := Nat.succ_le_succ hm
  obtain ⟨r₁,r₂,r₃,r₄⟩ := D.ordinary_half σ θ c
  refine row_blocks (coefficient_sizes D.one (D.capFactor_nonneg 2)
      (D.cutoff_bounds σ θ c x₀ hm₀).1).1
    (D.comp_coefficient σ θ c x₀ hm₀ hv i) (D.unit_coefficient σ θ c x₀ hm₀ C i)
    (D.angular_coefficient σ θ c x₀ hm₁ hv a) (D.frame_coefficient σ θ c x₀ hm₀ C i)
    (D.angular_coefficient σ θ c x₀ hm₁ hv) (fun j => D.frame_coefficient σ θ c x₀ hm₁ C j a)
    (D.comp_coefficient σ θ c x₀ hm₀ hv) (D.ordinary_one σ θ c C r₃ a)
    (D.shear_blocks σ θ c x₀ C hv p hm₁ a) (D.ordinary_one σ θ c C r₂)
    (D.ordinary_two σ θ c C r₁ a) (D.ordinary_two σ θ c C r₄ a)
    (fun j l => D.array_blocks σ θ c C (j,l,i)) fun t _ y => ?_
  have hn : D.cutoff σ θ c x₀ m y * D.cutoff σ θ c x₀ (m+1) y = D.cutoff σ θ c x₀ m y := by
    by_cases hy : y ∈ tsupport (D.cutoff σ θ c x₀ m)
    · rw [((D.initial_face σ θ c).2.2.2 x₀).1.nested m y hy,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  exact (congrArg (D.cutoff σ θ c x₀ m y * ·) (D.component_screen σ θ c y v i a)).trans
    (cut_row hn _ _ _ _ _ _ _ _ _ _
      (fun j => form D.g (𝔵 y) (D.E j (𝔵 y)) (𝔰 y a)) (fun l => D.comp σ θ v l (𝔵 y))
        fun j l => D.spatialArray (j,l,i) (𝔵 y))

/-- The block norm and the Besov norm of the cut component gradient at `S = 0`. -/
theorem gradient_bounds (p : Heat.Profiles) (hm : m ≤ 2) (i : Fin 3) :
    ∃ h : MemLp ((𝔩).list (D.cutGradient σ θ c x₀ m v i)) 2 volume,
      fixedRealFourier C (h.toLp ((𝔩).list (D.cutGradient σ θ c x₀ m v i))) ≤
        ENNReal.ofReal (capGradientCost K Λ * η) ∧
      leafBesov p 𝔩 (D.cutGradient σ θ c x₀ m v i) ≤
        ENNReal.ofReal (comparisonCost K (0+1) p * (capGradientCost K Λ * η)) := by
  have hk := (coefficient_sizes D.one (D.capFactor_nonneg 2) (D.cutoff_bounds σ θ c x₀ (m := m)
    (hm.trans (by norm_num))).1).1
  obtain ⟨h,hb⟩ := (gradient_entries hk (f := fun z : ℝ × R₂ =>
    (𝔩).list (D.cutGradient σ θ c x₀ m v i) z.2) fun a =>
      (D.gradient_row σ θ c x₀ C hv p hm i a).congr fun t _ y =>
        (D.cut_plane σ θ c x₀ (D.compD σ θ v i) y fun _ => a).trans
          (congrArg (D.cutoff σ θ c x₀ m y * ·)
            (D.capPlane_one σ θ c (D.compD σ θ v i) y fun _ => a))).at_zero
  refine ⟨h,hb,?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans (Planar.Bands.comparisonCost_ge_one p D.one (0+1)))]
  exact (leafBesov_le C p 𝔩 (D.leaf_bounds σ θ c).density h).trans (mul_le_mul_right hb _)

end CapData
end Curvature.Optical.Alignment
