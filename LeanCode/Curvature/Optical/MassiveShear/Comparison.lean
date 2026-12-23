import Curvature.Optical.MassiveShear.Comparison.Increment

/-!
# The localized split and the angular comparison on prepared faces

`st:a19-shear-sector:comparison`. For localized prepared data the fields `X°` and `Y°` add up to the
traceless shear at every point and are continuous together with all spatial and angular derivatives
up to both time caps. The field `X°` is bounded by `C_Rη` at every point and in `L² ∩ L⁶` on its own
faces, and `Y°` is bounded by `C_Rη` in `L² ∩ L⁶` on its own faces and in `L⁶(dV)`. The increment of
`Y°` between two angles is at most `C_qη|ω-ν|` in `L^q(dV)` for `q = 4, 6`.

The constant `C_q` is a function of `A`, `B` and `q` which is chosen from the comparison number, its
thresholds and the profiles, before all other parameters. Here `B` is the output of the buffer in
`st:a19-optical-buffer:geometry`. The constant `C_R` is chosen from the fixed parameters.
-/

open MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry (two)
open Buffer (BufferSlab Step)
open Localized (volumeCost volumeCost_one)
open Parabolic (SpatialRegular)
open PhaseSlab (chiHat)
open Prepared (splitCost splitCost_nonneg)
open Sharp (X)

/-- The comparison number of a prepared family is at least one. -/
theorem Prepared.comparison_one {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) : 1 ≤ K := by
  obtain ⟨α,hα⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space))).mpr zero_le_one
  exact ((D.bounds 0 ⟨α,hα⟩).slices ⟨0,left_mem_Icc.mpr D.pos.le⟩).one

/-- `st:a19-shear-sector:comparison`. The tensors are real multilinear forms on the full spacetime
slots, `L.own J α q` is the norm `sup_v ‖·‖_{L^q(H_{v,α},dt dA)}` and `L.bulk J q` is the norm of
`L^q(dV)`, both for the times in `J`, and the lengths are taken in the spatial frame of the buffer.
The number `B` is `BufferSlab.phaseConst A Λ I₀ (3*R)`. The interval may be a single time. -/
theorem localized_comparison {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) :
    ∃ Cq : ℝ → ℝ → ℝ≥0∞ → ℝ, (∀ A B q, 0 < Cq A B q) ∧
      ∀ (φ : Step) (Λ A I₀ C R Cₑ : ℝ), ∃ CR : ℝ, 0 < CR ∧
        ∀ {S h η : ℝ} (L : Localized T prof φ S h η Λ A I₀ C R Cₑ),
          (∀ p θ, L.bounded p θ + L.rest p θ = two (chiHat L.phase p θ)) ∧
          (∀ ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere,
            SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
                (fun z => L.bounded (z.1,z.2.1) (ψ.symm z.2.2)) ∧
              SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
                (fun z => L.rest (z.1,z.2.1) (ψ.symm z.2.2))) ∧
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ S →
            (∀ α, L.supremum (Icc a b) L.bounded + L.own (Icc a b) α 2 (fun p => L.bounded p α) +
              L.own (Icc a b) α 6 (fun p => L.bounded p α) ≤ ENNReal.ofReal (CR*η)) ∧
            (∀ α, L.own (Icc a b) α 2 (fun p => L.rest p α) +
              L.own (Icc a b) α 6 (fun p => L.rest p α) +
                L.bulk (Icc a b) 6 (fun p => L.rest p α) ≤ ENNReal.ofReal (CR*η)) ∧
            ∀ q : ℝ≥0∞, q = 4 ∨ q = 6 → ∀ α ν : Sphere,
              L.bulk (Icc a b) q (fun p => L.rest p α - L.rest p ν) ≤
                ENNReal.ofReal (Cq A (BufferSlab.phaseConst A Λ I₀ (3*R)) q * η *
                  ‖(α : Space) - ν‖) := by
  have hC := residualCost_pos T prof
  have hs := splitCost_nonneg T prof
  have hv (A B : ℝ) (q : ℝ≥0∞) : 0 < volumeCost A B q :=
    zero_lt_one.trans_le (volumeCost_one A B q)
  refine ⟨fun A B q => Real.pi/2 * volumeCost A B q * ((1+4*|K|)*residualCost T prof),
    fun A B q => ?_,fun φ Λ A I₀ C R Cₑ => ?_⟩
  · have := hv A B q
    positivity
  let V := volumeCost A (BufferSlab.phaseConst A Λ I₀ (3*R)) 6
  have hV : 0 < V := hv _ _ _
  let c := 2*splitCost T prof + |K| + |Cₑ|
  have hc : 0 ≤ c := by positivity
  refine ⟨3*c + (2+V)*residualCost T prof,by positivity,fun {S h η} L =>
    ⟨fun p θ => Localized.bounded_add_rest,fun ψ hψ => L.fields_regular hψ,fun a b ha _ hb => ?_⟩⟩
  have hI : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha hb
  have hη := L.size.1
  have hK : 0 ≤ K := zero_le_one.trans L.comparison_one
  have hCₑ : 0 ≤ Cₑ := zero_le_one.trans L.one_le_Cₑ
  refine ⟨fun α => ?_,fun α => ?_,fun q hq α ν => ?_⟩
  · obtain ⟨h₂,h₆⟩ := L.bounded_own α (I := Icc a b) hK
    have h₀ := L.supremum_le hI
    have h₁ : (splitCost T prof + Cₑ)*η ≤ c*η := mul_le_mul_of_nonneg_right
      (by simp only [c,abs_of_nonneg hK,abs_of_nonneg hCₑ]; linarith) hη
    have h₃ : (2*splitCost T prof + K + Cₑ)*η = c*η := by
      simp only [c,abs_of_nonneg hK,abs_of_nonneg hCₑ]
    rw [h₃] at h₂ h₆
    refine (add_le_add (add_le_add (h₀.trans (ENNReal.ofReal_le_ofReal h₁)) h₂) h₆).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₄ : 0 ≤ (2+V)*residualCost T prof*η := by positivity
    linarith
  · obtain ⟨ϑ,hϑ⟩ : ∃ ϑ : Angular.planeAt α, ‖ϑ‖ = 1 := by
      haveI : Nontrivial (Angular.planeAt α) := Module.nontrivial_of_finrank_pos (R := ℝ)
        (by rw [Angular.planeAt_finrank]; norm_num)
      exact exists_norm_eq (Angular.planeAt α) zero_le_one
    have h₂ := L.rest_own α (I := Icc a b) fun v =>
      (L.split.residual_faces v hϑ).1.2 2 (.inl rfl)
    have h₆ := L.rest_own α (I := Icc a b) fun v =>
      (L.split.residual_faces v hϑ).1.2 6 (.inr rfl)
    refine (add_le_add (add_le_add h₂ h₆) (L.rest_volume (I := Icc a b) α)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₄ : 0 ≤ 3*c*η := by positivity
    change residualCost T prof*η + residualCost T prof*η + V*(residualCost T prof*η) ≤ _
    linarith
  · have h := L.rest_increment hK (I := Icc a b) hq α ν
    rwa [abs_of_nonneg hK]

end Curvature.Optical.MassiveShear
