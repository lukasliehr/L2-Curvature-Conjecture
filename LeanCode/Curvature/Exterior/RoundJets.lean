import Curvature.Exterior.RoundJets.Components

/-!
# Round angular jets in the exterior phase

Lemma 70.29 (`st:fd094-2:round-jets`). The ordered charts of the
initial graph construction have a common bound for every jet order.
The degree-zero extension uses the round connection on angular slots.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Real Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space)
open Initial.Cap.Outer (lift smooth_radial)
open Initial.CapArea (Frame)
open Optical.JetProducts (jet nonneg)
open Sobolev (MultiIndex)

set_option synthInstance.maxSize 3072

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

theorem lift_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space × Sphere → E} {O : Set Space}
    (hf : ContMDiffOn I 𝓘(ℝ,E) ∞ f (O ×ˢ univ)) :
    ContDiffOn ℝ ∞ (lift f) (O ×ˢ ({0} : Set Space)ᶜ) :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (smooth_radial.comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2))
    (fun _ hz => ⟨hz.1,trivial⟩))

/-- The order alone determines the constant, before the choice of
output space, domain, function, chart, point and orthonormal frame. -/
theorem estimate (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {O : Set Space} {F : Space × Sphere → E} {c : Index} {w : W}
      {γ : MultiIndex 3} {j : ℕ},
      IsOpen O → ContMDiffOn I 𝓘(ℝ,E) ∞ F (O ×ˢ univ) →
      w.fst ∈ O → w.snd ∈ U → (∑ i, γ i) + j ≤ m →
      ∀ b : Frame (omega c w.snd),
        length b (mixed F γ j w.fst (omega c w.snd)) ≤ C * jet m (pullback c F) w := by
  obtain ⟨B,hB,hb⟩ := coefficients_jets m
  obtain ⟨K,hK,hk⟩ := lift_bound m
  have hB' := zero_lt_one.trans_le hB
  have hK' := zero_lt_one.trans_le hK
  let A := 1 + 2^m * (m:ℝ) * B
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA' := zero_lt_one.trans_le hA
  refine ⟨√((2:ℝ)^m) * A^m * K, by positivity,?_⟩
  intro E _ _ O F c w γ j ho hf hy hz h b
  let p := omega c w.snd
  have hp := lift_smooth hf
  have hx : (w.fst,p.val) ∈ O ×ˢ ({0} : Set Space)ᶜ :=
    ⟨hy,ne_zero_of_mem_unit_sphere p⟩
  have hg := pullback_smooth (c := c) hz (hf.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (w.fst,p) ∈ O ×ˢ univ from ⟨hy,trivial⟩)))
  have ht := joint_bound (ho.prod isClosed_singleton.isOpen_compl) hp hx hB
    (hb w.fst p) h
  have hj : j ≤ m := (Nat.le_add_left _ _).trans h
  have h₁ := Real.sqrt_le_sqrt (pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) hj)
  have h₂ := pow_le_pow_right₀ hA hj
  have h₃ : 0 ≤ jet m (pullback c F) w := nonneg
  have h₄ := (mixed_bound ho hp hy γ j p).trans ht
  refine (length_le b _).trans ?_
  exact (mul_le_mul h₁ (h₄.trans (mul_le_mul h₂ (hk hz hg) nonneg (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Curvature.Exterior.RoundJets
