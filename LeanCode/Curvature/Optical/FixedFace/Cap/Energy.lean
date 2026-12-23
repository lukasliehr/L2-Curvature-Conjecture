import Curvature.Optical.FixedFace.Cap.Incoming
import Curvature.Optical.FixedFace.Cap.InitialEnergy

/-!
# The first energy of k on a fixed null face

Proposition `st:first-optical:fixed-k:energy`. The cylinder energy, the five projected fields, the
initial norms of order one half and the two incoming derivatives are bounded by the preceding
lemmas for `n dt dA_t`. Since `n ≥ 1/2`, the square norms for `dt dA_t` are at most `√2` times
larger.
-/

open Filter Function Module Set MeasureTheory
open scoped ContDiff Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one two)
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Sharp.Frame (SlabField Smooth)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S)

local notation "𝓗" => C.plane v hs

/-- The measure `dt dA_t` is at most twice `n dt dA_t`. -/
theorem μ_le : (𝓗).μ ≤ (2:ℝ≥0∞) • (𝓗).ν := by
  change _ ≤ (2:ℝ≥0∞) • (𝓗).μ.withDensity fun z => ENNReal.ofReal ((𝓗).n z)
  rw [← withDensity_smul' _ _ (by simp)]
  refine Eq.trans_le (by rw [withDensity_const,one_smul])
    (withDensity_mono (μ := (𝓗).μ) (f := fun _ => 1) ?_)
  filter_upwards [C.domain_ae v hs] with z hz
  have h := ((𝓗).lapse z hz).1
  rw [Pi.smul_apply,smul_eq_mul,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.one_le_ofReal.mpr (by linarith only [h])

/-- The square norms for the two measures of the face. -/
theorem bulk_change (f : Base → ℝ) :
    eLpNorm f 2 (𝓗).μ ≤ ENNReal.ofReal √2 * eLpNorm f 2 (𝓗).ν := by
  refine (eLpNorm_mono_measure f (C.μ_le v hs)).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul]
  refine congrArg (· * eLpNorm f 2 (𝓗).ν) ?_
  rw [Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_pos two_pos]
  norm_num

theorem energy_change {r : ℕ} (F : SlabField 0 r) :
    (𝓗).E₀ F ≤ ENNReal.ofReal √2 * (𝓗).E F := by
  have h₁ (x : ℝ≥0∞) : x ≤ ENNReal.ofReal √2 * x :=
    le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr
      (Real.one_le_sqrt.mpr one_le_two))
  rw [PlaneEnergy.E₀,PlaneEnergy.E,PlaneEnergy.energy,PlaneEnergy.energy]
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (C.bulk_change v hs _)
    (C.bulk_change v hs _)) (C.bulk_change v hs _)) (h₁ _)) (h₁ _)

/-- The norm on the initial section of k as a section of the restricted slice tensors. -/
def secondHalf : ℝ≥0∞ := C.sliceHalf v hs (left_mem_Icc.mpr hs.1.le)
  fun y => two (B.product.k (C.faceIn v (0,y)))

theorem secondHalf_le : C.secondHalf v hs ≤ C.initialHalf v hs :=
  ((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add

end Charts

/-- **Proposition** `st:first-optical:fixed-k:energy`. The hypothesis is the bound for the sum of
the norms of `α,β,ρ,σ,β̲` for `n dt dA_t`, and m is either of the two measures of the face. The
norms of `𝒦` and `D𝒦`, the initial norm of k and the energies of `κ,κ̄,δ-a_V,δ+a_V,k_P` are of
size η. So are all initial norms of order one half in `Charts.initialHalf`. If the energy of ζ is
at most `h+Kη` then the derivatives `∇^P_B κ` and `Bδ` are of size η as well. -/
theorem second_energy (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      ∑ i, eLpNorm (fun z => C.curvatureSizes v F.time z i) 2 F.plane.ν ≤ ENNReal.ofReal η →
        C.initialHalf v F.time ≤ ENNReal.ofReal (c*η) ∧
        ∀ m : Measure Base, m = F.plane.ν ∨ m = F.plane.μ →
          eLpNorm (fun z => √(∑ i, F.cylinder.lengthSq z (F.cylinder.K z (F.cylinder.frame z i))))
              2 m +
            eLpNorm (fun z => √(F.cylinder.square (F.cylinder.D F.cylinder.K) z)) 2 m +
              C.secondHalf v F.time + ∑ i, F.plane.energy m (C.energyField v i) ≤
                ENNReal.ofReal (c*η) ∧
          (F.plane.E (C.faceField v fun p => one (C.zeta p)) ≤ ENNReal.ofReal (h + K*η) →
            eLpNorm (F.plane.length (C.faceField v C.incomingKappa)) 2 m +
              eLpNorm (fun z => C.incomingDelta (C.faceIn v z)) 2 m ≤ ENNReal.ofReal (c*η)) := by
  obtain ⟨c₁,h₁,H₁⟩ := cylinder_energy K Λ hK hΛ
  obtain ⟨c₂,h₂,H₂⟩ := energy_projections K Λ hK hΛ
  obtain ⟨c₃,h₃,H₃⟩ := energy_initial K Λ hK hΛ
  obtain ⟨c₄,h₄,H₄⟩ := energy_incoming K Λ hK hΛ
  have h2 : 1 ≤ √(2:ℝ) := Real.one_le_sqrt.mpr one_le_two
  have hr : 0 ≤ √(2:ℝ) := Real.sqrt_nonneg _
  refine ⟨√2 * (c₁ + c₂ + c₃ + c₄),by positivity,fun S η B C v s h F hG => ?_⟩
  have hη := B.range.1
  have hG' : eLpNorm (C.curvatureSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal η :=
    (C.curvatureSize_sum v F.time).trans hG
  have e₁ := le_self_add.trans (H₁ S η B C v s h F hG')
  have e₂ := H₂ S η B C v s h F (.inr hG)
  have e₃ := H₃ S η B C v s h F
  have n₁ : 0 ≤ c₁ * η := mul_nonneg h₁.le hη
  have n₂ : 0 ≤ c₂ * η := mul_nonneg h₂.le hη
  have n₃ : 0 ≤ c₃ * η := mul_nonneg h₃.le hη
  have n₄ : 0 ≤ c₄ * η := mul_nonneg h₄.le hη
  have hn (r a : ℝ) (hr : 1 ≤ r) (ha : 0 ≤ a) : a ≤ r * a := le_mul_of_one_le_left ha hr
  have g₁ : c₁ * η + c₃ * η + c₂ * η ≤ c₁ * η + c₂ * η + c₃ * η + c₄ * η := by linarith
  have hc : √2 * (c₁ * η + c₂ * η + c₃ * η + c₄ * η) = √2 * (c₁ + c₂ + c₃ + c₄) * η := by ring
  have b₁ : ENNReal.ofReal (c₁ * η) + ENNReal.ofReal (c₃ * η) + ENNReal.ofReal (c₂ * η) =
      ENNReal.ofReal (c₁ * η + c₃ * η + c₂ * η) := by
    rw [ENNReal.ofReal_add (add_nonneg n₁ n₃) n₂,ENNReal.ofReal_add n₁ n₃]
  have b₂ {x : ℝ≥0∞} {a : ℝ} (hx : x ≤ ENNReal.ofReal a) :
      ENNReal.ofReal √2 * x ≤ ENNReal.ofReal (√2 * a) := by
    rw [ENNReal.ofReal_mul hr]
    exact mul_le_mul_right hx _
  have hh := (C.secondHalf_le v F.time).trans e₃
  have hs := (add_le_add (add_le_add e₁ hh) e₂).trans_eq b₁
  refine ⟨e₃.trans (ENNReal.ofReal_le_ofReal ?_),fun m hm => ?_⟩
  · rw [← hc]
    exact (by linarith : c₃ * η ≤ c₁ * η + c₂ * η + c₃ * η + c₄ * η).trans
      (hn _ _ h2 (by positivity))
  have t₁ (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ c₁ * η + c₂ * η + c₃ * η + c₄ * η) :
      a ≤ √2 * (c₁ + c₂ + c₃ + c₄) * η := by
    rw [← hc]
    exact ha'.trans (hn _ _ h2 (by positivity))
  have t₂ (a : ℝ) (ha' : a ≤ c₁ * η + c₂ * η + c₃ * η + c₄ * η) :
      √2 * a ≤ √2 * (c₁ + c₂ + c₃ + c₄) * η := by
    rw [← hc]
    exact mul_le_mul_of_nonneg_left ha' hr
  rcases hm with rfl | rfl
  · exact ⟨hs.trans (ENNReal.ofReal_le_ofReal (t₁ _ (by positivity) g₁)),fun hζ =>
      (H₄ S η B C v s h F hG' hζ).trans (ENNReal.ofReal_le_ofReal (t₁ _ n₄ (by linarith)))⟩
  · constructor
    · refine le_trans ?_ ((b₂ hs).trans (ENNReal.ofReal_le_ofReal (t₂ _ g₁)))
      rw [mul_add,mul_add,mul_add,Finset.mul_sum]
      refine add_le_add (add_le_add (add_le_add (C.bulk_change v F.time _)
        (C.bulk_change v F.time _)) (le_mul_of_one_le_left zero_le
          (ENNReal.one_le_ofReal.mpr h2))) (Finset.sum_le_sum fun i _ => C.energy_change v F.time _)
    · intro hζ
      refine le_trans ?_ ((b₂ (H₄ S η B C v s h F hG' hζ)).trans
        (ENNReal.ofReal_le_ofReal (t₂ _ (by linarith))))
      rw [mul_add]
      exact add_le_add (C.bulk_change v F.time _) (C.bulk_change v F.time _)

end Curvature.Optical.FixedFace
