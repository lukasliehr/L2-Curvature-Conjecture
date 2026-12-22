import Curvature.Initial.Antipodal.Gap
import Curvature.Initial.Antipodal.Patches

/-!
# Opposite coarse patches

Apply the positive gap only inside a single band, before any global
spatial L² estimate is available.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Sphere Space)
open ScalarAssembly
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)
open Bounds (D)

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {ha : A1 u R₀}
    {U H ε B Λ : ℝ} (P : Partitions)

theorem opposite_pair (hB : 2 ≤ B) (hU : 0 ≤ U) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hΛ : 1 ≤ Λ)
    (hc : ∀ {f : D}, f ∈ band Λ B → Control a ha U H ε f)
    {f : D} (hf : f ∈ band Λ B) {s t : Fin P.N} (ho : P.opposite s t) :
    ‖pair (a.M plus (P.coarse s f)) (a.M plus (P.coarse t f))‖ ≤
      6 * B^2 * U * H * ε * ‖f.val‖^2 := by
  have hb : 0 < B := by linarith
  have hl : 0 < Λ := by linarith
  have hr : 0 < B * Λ := by positivity
  have hd : 0 < Λ / (2 * B) := by positivity
  let W (i : Fin P.N) := patch P i (Λ/B) hr
  have est (i) : Estimate a ha U H ε (W i) := by
    refine ⟨hU,mul_nonneg hH hε,fun v => hc ?_⟩
    change ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → ((W i).input v).val ξ = 0
    filter_upwards [(W i).input_mem v] with ξ he hx
    exact he fun hm => hx hm.1
  obtain ⟨e,he,hs,ht⟩ := opposite_direction P ho
  have hp : ∀ ξ ∈ (W s).E, Λ / (2 * B) ≤ ⟪e,ξ⟫_ℝ - 0 := by
    intro ξ hξ
    rw [sub_zero,projection]
    have hn : Λ/B ≤ ‖ξ‖ := hξ.1.1
    exact (show Λ / (2 * B) = Λ/B * (1/2) by ring).trans_le
      (mul_le_mul hn (hs _ hξ.2) (by norm_num) (norm_nonneg _))
  have hq : ∀ ξ ∈ (W t).E, Λ / (2 * B) ≤ 0 - ⟪e,ξ⟫_ℝ := by
    intro ξ hξ
    rw [zero_sub,projection,← mul_neg]
    have hn : Λ/B ≤ ‖ξ‖ := hξ.1.1
    exact (show Λ / (2 * B) = Λ/B * (1/2) by ring).trans_le
      (mul_le_mul hn (le_neg.mpr (ht _ hξ.2)) (by norm_num) (norm_nonneg _))
  have hv := patch_mem P s hr (v := f) (l := Λ/B) hf
  have hw := patch_mem P t hr (v := f) (l := Λ/B) hf
  refine ((est s).gap (est t) he 0 hd hd hp hq (v := P.coarse s f) (w := P.coarse t f)
    hv hw).trans ?_
  change 3 * (B * Λ + B * Λ) * U * H * ε * _ * _ / _ ≤ _
  calc
    _ ≤ 3 * (B * Λ + B * Λ) * U * H * ε * ‖f.val‖ * ‖f.val‖ /
        (Λ / (2 * B) + Λ / (2 * B)) := by
      gcongr <;> exact coarse_norm _ _ _
    _ = _ := by field_simp; ring

/-- (P4) with only the band estimates at the given ratio. -/
theorem p4 (hB : 2 ≤ B) (hU : 0 ≤ U) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hc : ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {f : D}, f ∈ band Λ B → Control a ha U H ε f) :
    P4 a P B (6 * B^2 * (P.N:ℝ)^2 * U * H * ε) := by
  refine ⟨hB,by positivity,?_,?_⟩
  · intro Λ hΛ f hf z _
    exact ⟨(hc hΛ (P.alpha.cut_band hf z.1)).mem,(hc hΛ (P.alpha.cut_band hf z.2)).mem⟩
  intro Λ hΛ f hf
  have hn : (P.opposites.card : ℝ) ≤ (P.N:ℝ)^2 := by
    have hh := Finset.card_le_univ P.opposites
    rw [Fintype.card_prod,Fintype.card_fin,← sq] at hh
    exact_mod_cast hh
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ P.opposites, 6 * B^2 * U * H * ε * ‖f.val‖^2 := by
      exact Finset.sum_le_sum fun z hz => opposite_pair P hB hU hH hε hΛ (hc hΛ) hf
        ((P.mem_opposites z).mp hz)
    _ ≤ (P.N:ℝ)^2 * (6 * B^2 * U * H * ε * ‖f.val‖^2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

end Curvature.Initial.Antipodal
