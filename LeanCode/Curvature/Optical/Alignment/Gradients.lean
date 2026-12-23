import Curvature.Optical.Alignment.Gradients.CapResult
import Curvature.Optical.Alignment.Gradients.SlabResult

/-!
# Localized component gradients

Lemma `st:fd115-3:gradients`. For a round unit direction v let `w_i = g(W,E_i)` be the components of
`W = d_ωN[v]` in the common frame. The cut section differentials `ϑ_md_Pw_i`, `m ≤ 2`, have block
norm and Besov norm at most `Cη`, uniformly in the face, the direction, the center and the time. The
differential is expressed by the shear, the ordinary fields and the connection arrays, with
coefficients which are multipliers of the block norm after the cutoffs are inserted.
-/

open MeasureTheory Module Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Optical.NormalData (Sign)
open Planar.Bands (Pq comparisonCost fixedRealFourier realFourier)
open Sharp (Cutoff)

/-- **Lemma** `st:fd115-3:gradients`, the localized component gradients. The constant M only depends
on the cutoff of the blocks, the heat profiles, K and Λ. For `S > 0` the block norm `𝒳_∞` of the
component list plus the planar norm `𝓑⁰ = 𝒫_∞` is at most `Mη`, and so is the Besov norm on the leaf
at every time. For `S = 0` these are the block norm and the Besov norm of the single slice. The norm
`leafBesov` is infinite for fields which are not square integrable on the leaf. -/
theorem component_gradients (C : Cutoff) (p : Heat.Profiles) (K Λ : ℝ) : ∃ M : ℝ, 0 < M ∧
    (∀ {S η : ℝ} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ),
      ‖v‖ = 1 → ∀ (x₀ : Space), ∀ m ≤ 2, ∀ i : Fin 3,
        let Q := D.planar σ θ c
        realFourier C ⊤ S (Q.A.entries (D.cutGradient σ θ c x₀ m v i)) +
          Pq p ⊤ (Q.A.toSlab Q.coordinates.density) (D.cutGradient σ θ c x₀ m v i) ≤
            ENNReal.ofReal (M*η) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc 0 S), leafBesov p (Q.A.leaf t ht)
          (fun y => D.cutGradient σ θ c x₀ m v i (t,y)) ≤ ENNReal.ofReal (M*η)) ∧
    ∀ {η : ℝ} (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ),
      ‖v‖ = 1 → ∀ (x₀ : Space), ∀ m ≤ 2, ∀ i : Fin 3,
        ∃ h : MemLp ((D.leaf σ θ c).list (D.cutGradient σ θ c x₀ m v i)) 2 volume,
          fixedRealFourier C (h.toLp ((D.leaf σ θ c).list (D.cutGradient σ θ c x₀ m v i))) +
            leafBesov p (D.leaf σ θ c) (D.cutGradient σ θ c x₀ m v i) ≤
              ENNReal.ofReal (M*η) := by
  let q := comparisonCost K (0+1) p
  let M := max 1 (max (max (slabGradientCost p K Λ) (q * slabGradientCost p K Λ))
    (max (capGradientCost K Λ) (q * capGradientCost K Λ)))
  have h₁ : slabGradientCost p K Λ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have h₂ : q * slabGradientCost p K Λ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have h₃ : capGradientCost K Λ ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₄ : q * capGradientCost K Λ ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hle {a η : ℝ} (h : a ≤ M) (hη : 0 ≤ η) : ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (M*η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hη)
  have hadd {η : ℝ} (hη : 0 ≤ η) :
      ENNReal.ofReal (M*η) + ENNReal.ofReal (M*η) = ENNReal.ofReal (2*M*η) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hM.le hη) (mul_nonneg hM.le hη)]
    congr 1
    ring
  refine ⟨2*M,by positivity,?_,?_⟩
  · intro S η D σ θ c v hv x₀ m hm i
    obtain ⟨b₁,b₂⟩ := D.gradient_bounds σ θ c x₀ C hv hm i
    rw [← mul_assoc] at b₁ b₂
    refine ⟨(add_le_add ((D.gradient_blocks σ θ c x₀ C hv hm i).trans (hle h₁ D.range.1))
      (b₁.trans (hle h₂ D.range.1))).trans_eq (hadd D.range.1),fun t ht => ?_⟩
    exact ((b₂ t ht).trans (hle h₂ D.range.1)).trans (le_self_add.trans_eq (hadd D.range.1))
  · intro η D σ θ c v hv x₀ m hm i
    obtain ⟨h,b₁,b₂⟩ := D.gradient_bounds σ θ c x₀ C hv p hm i
    rw [← mul_assoc] at b₂
    exact ⟨h,(add_le_add (b₁.trans (hle h₃ D.range.1)) (b₂.trans (hle h₄ D.range.1))).trans_eq
      (hadd D.range.1)⟩

end Curvature.Optical.Alignment
