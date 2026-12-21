import Curvature.Parabolic.Composition.Transfer
import Curvature.Parabolic.Composition.Compact

/-!
# Substitution at a fixed parameter

Lemma 20.9. Only compactly supported approximants enter the
differentiation estimates. The output and its norm are defined
on the full Sobolev space by completeness and evaluation.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)

open Sobolev (Hs)
open Sobolev.Product (size H4 four_gt uniform)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

namespace Static
variable {G : X × Z → ℝ} {y₀ y₁ : X} {r : ℝ} (h : Static G y₀ y₁ r)
    {ρ A R : ℝ} {q p : H4 Z}

def cost (A r R : ℝ) := Compact.C * A * (1+r) * (1+R)^4

theorem compact_bound (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (hb : Bound G 4 ρ A) {u : 𝓢(X,Z)} (hu : HasCompactSupport u)
    (hu' : ∀ x, ‖u x‖ ≤ ρ) (huR : size 4 u ≤ R) :
    ‖h.compact u hu‖ ≤ cost A r R := by
  simpa only [compact,cost,size,Nat.cast_ofNat] using!
    Compact.bound h.smooth h.exterior h.radius h.outside hρ hA hR hb hu hu' huR

theorem compact_diff (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (hb : Bound G 5 ρ A) {u v : 𝓢(X,Z)} (hu : HasCompactSupport u)
    (hu' : ∀ x, ‖u x‖ ≤ ρ) (huR : size 4 u ≤ R) (hv : HasCompactSupport v)
    (hv' : ∀ x, ‖v x‖ ≤ ρ) (hvR : size 4 v ≤ R) :
    dist (h.compact u hu) (h.compact v hv) ≤ cost A r R *
      dist (Hs.ofRealSchwartz 4 u) (Hs.ofRealSchwartz 4 v) := by
  rw [← dist_eq,compact,compact,← dist_eq]
  exact Compact.difference h.smooth h.exterior h.radius h.outside hρ hA hR hb
    hu hu' huR hv hv' hvR

theorem convergent {u : ℕ → 𝓢(X,Z)} (hu : ∀ n, HasCompactSupport (u n))
    (ht : Tendsto (fun n => Hs.ofRealSchwartz 4 (u n)) atTop (𝓝 q)) :
    ∃ f : H4 ℝ, Tendsto (fun n => h.compact (u n) (hu n)) atTop (𝓝 f) := by
  let ρ := uniform q + 1
  let R := ‖q‖ + 1
  have hρ : 0 < ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hR : 0 < R := by unfold R; positivity
  have hh := eventually_bound ht (lt_add_one (uniform q)) (lt_add_one ‖q‖)
  let A := (Γ G 5 ρ).toReal
  have hb := bound_gamma h.smooth h.exterior h.outside 5 ρ
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have h₁ : Tendsto (fun z : ℕ × ℕ => z.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (fun z : ℕ × ℕ => z.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hd := ((ht.comp h₁).dist (ht.comp h₂)).const_mul (cost A r R)
  rw [dist_self,mul_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h₁.eventually hh,h₂.eventually hh] with z hz hz'
  exact h.compact_diff hρ ENNReal.toReal_nonneg hR hb
    (hu z.1) hz.1 hz.2 (hu z.2) hz'.1 hz'.2

include h in
theorem exists_value (q : H4 Z) : ∃ f : H4 ℝ,
    ∀ x, rep f x = G (x,rep q x) - G (y₁,0) := by
  obtain ⟨u,hu,ht⟩ := approx q
  obtain ⟨f,hf⟩ := h.convergent hu ht
  exact ⟨f,h.limit_value hu ht hf⟩

def value (h : Static G y₀ y₁ r) (q : H4 Z) := (h.exists_value q).choose

theorem value_apply (q : H4 Z) (x : X) :
    rep (h.value q) x = G (x,rep q x) - G (y₁,0) := (h.exists_value q).choose_spec x

theorem value_limit {u : ℕ → 𝓢(X,Z)} (hu : ∀ n, HasCompactSupport (u n))
    (ht : Tendsto (fun n => Hs.ofRealSchwartz 4 (u n)) atTop (𝓝 q)) :
    Tendsto (fun n => h.compact (u n) (hu n)) atTop (𝓝 (h.value q)) := by
  obtain ⟨f,hf⟩ := h.convergent hu ht
  have he : f = h.value q :=
    Composition.ext fun x => (h.limit_value hu ht hf x).trans (h.value_apply q x).symm
  rwa [he] at hf

theorem open_bound (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (hb : Bound G 4 ρ A) (hqρ : uniform q < ρ) (hqR : ‖q‖ < R) :
    ‖h.value q‖ ≤ cost A r R := by
  obtain ⟨u,hu,ht⟩ := approx q
  refine le_of_tendsto (h.value_limit hu ht).norm ?_
  filter_upwards [eventually_bound ht hqρ hqR] with n hn
  exact h.compact_bound hρ hA hR hb (hu n) hn.1 hn.2

theorem open_difference (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (hb : Bound G 5 ρ A) (hqρ : uniform q < ρ) (hqR : ‖q‖ < R)
    (hpρ : uniform p < ρ) (hpR : ‖p‖ < R) :
    ‖h.value q - h.value p‖ ≤ cost A r R * ‖q-p‖ := by
  obtain ⟨u,hu,ht⟩ := approx q
  obtain ⟨v,hv,ht'⟩ := approx p
  rw [← dist_eq_norm,← dist_eq_norm]
  refine le_of_tendsto_of_tendsto ((h.value_limit hu ht).dist (h.value_limit hv ht'))
    ((ht.dist ht').const_mul _) ?_
  filter_upwards [eventually_bound ht hqρ hqR,eventually_bound ht' hpρ hpR] with n hn hn'
  exact h.compact_diff hρ hA hR hb (hu n) hn.1 hn.2 (hv n) hn'.1 hn'.2

end Static
end Curvature.Parabolic.Composition
