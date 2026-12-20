import Curvature.Extension.Classical.Interior.Kernels.Jet
import Curvature.Extension.Classical.Interior.Kernels.Correction

/-!
# The separated kernel estimate on the fixed shell

Project before taking derivative bounds to respect the two gains.
Both slots have the same final power `b⁻ᵐ⁻³`, uniform on the full
range of admissible sources, cutoffs and unit direction words.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

namespace Kernels

variable {c b D E : ℝ} {w : Radial.Dir → X → SourceValue} {S : Set X} {μ : X → ℝ}
    {m q r : ℕ} {σ : Fin m → X}

private theorem slot_uniform (m : ℕ) (hc : 0 < c) (hD : 0 < D)
    {K : Radial.Dir → X → KernelValue}
    (hs : ∀ a z, z ≠ 0 → ContDiffAt ℝ ∞ (K a) z)
    (hh : ∀ a, Radial.Homogeneous (-(q : ℤ)) (K a))
    (hr : r ≤ 2) (hq : q+r ≤ 3) (L : CorrectionValue →L[ℝ] Sym) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : Radial.Dir → X → SourceValue) (μ : X → ℝ) (b E : ℝ),
      (∀ a, Continuous (w a)) → (∀ a, Integrable (w a)) →
      (∀ a, lpNorm (w a) 1 volume ≤ E) → 0 ≤ E → ContDiff ℝ ∞ μ →
      (∀ l : ℕ, l ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ l μ x‖ ≤ D * (b ^ l)⁻¹) →
      0 < b → b ≤ 1 → ∀ σ : Fin m → X, UnitDirections σ → ∀ l : ℕ, l ≤ r → ∀ x,
      ‖iteratedFDeriv ℝ l (fun y => μ y • jet σ (L ∘ family q c b K w) y) x‖ ≤
        B * (b ^ (m+3))⁻¹ * E := by
  obtain ⟨C, hC, h⟩ := family_uniform hc hs hh
  let A := fun n => ‖L‖ * C n
  have ha (n : ℕ) : 0 ≤ A n := mul_nonneg (norm_nonneg L) (hC n)
  refine ⟨jetCost m D A, jetCost_nonneg m hD.le ha, fun w μ b E hw hi hE he hμ hd hb hb' σ hσ
    l hl x => ?_⟩
  have hv := family_smooth hc hb hs hh hw hi
  exact cutoff_jet_bound hb hb' he hD.le ha hμ hd (L.contDiff.comp hv)
    (post_bound L hv (h b E hb w hw hi hE)) hσ (hl.trans hr) (by omega) x

theorem first_jet (hc : 0 < c) (hb : 0 < b) (hw : ∀ a, Continuous (w a))
    (hi : ∀ a, Integrable (w a)) (μ : X → ℝ) (σ : Fin m → X) :
    first (μ • jet σ (farField c b w)) =
      fun x => μ x • jet σ (firstL ∘ family 1 c b high w) x := by
  funext x
  change firstL (μ x • jet σ (farField c b w) x) = _
  rw [map_smul, ← jet_comp (farField_smooth hc hb hw hi).contDiffAt, farField_first hc hb hw hi]

theorem second_jet (hc : 0 < c) (hb : 0 < b) (hw : ∀ a, Continuous (w a))
    (hi : ∀ a, Integrable (w a)) (μ : X → ℝ) (σ : Fin m → X) :
    second (μ • jet σ (farField c b w)) =
      fun x => μ x • jet σ (secondL ∘ family 2 c b low w) x := by
  funext x
  change secondL (μ x • jet σ (farField c b w) x) = _
  rw [map_smul, ← jet_comp (farField_smooth hc hb hw hi).contDiffAt, farField_second hc hb hw hi]

private theorem far_agrees (hc : 0 < c) (hb : 0 < b) (hw : ∀ a, Continuous (w a))
    (hi : ∀ a, Integrable (w a)) (hp : ∀ᶠ x in 𝓝ˢ S, μ x = 1)
    (hs : ∀ x ∈ tsupport μ, ∀ a y, w a y ≠ 0 → c*b ≤ ‖x-y‖) (σ : Fin m → X) :
    μ • jet σ (farField c b w) =ᶠ[𝓝ˢ S] jet σ (shellConvolve w) := by
  have he := farField_germ hc hb hw hi hp hs
  filter_upwards [hp, he.eventually_nhdsSet] with x hx h
  change μ x • jet σ (farField c b w) x = _
  rw [hx, one_smul, jet, jet, (EventuallyEq.iteratedFDeriv ℝ
    (show farField c b w =ᶠ[𝓝 x] shellConvolve w from h) m).eq_of_nhds]

end Kernels
open Kernels

theorem kernel_far (m : ℕ) {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : Radial.Dir → X → SourceValue) (μ : X → ℝ) (S : Set X)
      (b E : ℝ), (∀ a, ContDiff ℝ ∞ (w a)) → (∀ a, Integrable (w a)) →
      (∀ a, lpNorm (w a) 1 volume ≤ E) → ContDiff ℝ ∞ μ →
      tsupport μ ⊆ (shellG : Set X) → (∀ᶠ x in 𝓝ˢ S, μ x = 1) →
      (∀ l : ℕ, l ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ l μ x‖ ≤ D * (b ^ l)⁻¹) →
      0 < b → b ≤ 1 → (∀ x ∈ tsupport μ, ∀ a y, w a y ≠ 0 → c*b ≤ ‖x-y‖) →
      Controls S m (shellConvolve w) (B * (b ^ (m+3))⁻¹ * E) := by
  obtain ⟨A, hA, ha⟩ := slot_uniform m hc hD (q := 1) (r := 2)
    high_smooth high_homogeneous le_rfl (by decide) firstL
  obtain ⟨T, hT, ht⟩ := slot_uniform m hc hD (q := 2) (r := 1)
    low_smooth low_homogeneous (by decide) (by decide) secondL
  let C := orderedCost 2 (-1/2) + orderedCost 1 (-3/2)
  have hc' : 0 ≤ C := add_nonneg (orderedCost_nonneg _ _) (orderedCost_nonneg _ _)
  refine ⟨C * (A+T), by positivity, fun w μ S b E hw hi hE hμ hsup hp hd hb hb' hs σ hσ => ?_⟩
  have he := (lpNorm_nonneg (f := w (0,false)) (p := 1) (μ := volume)).trans (hE (0,false))
  have hw' (a) := (hw a).continuous
  let v := μ • jet σ (farField c b w)
  have hv : ContDiff ℝ ∞ v := hμ.smul (smooth_jet (farField_smooth hc hb hw' hi) σ)
  have htv : tsupport v ⊆ (shellG : Set X) :=
    (tsupport_smul_subset_left μ (jet σ (farField c b w))).trans hsup
  have h₁ (l : ℕ) (hl : l ≤ 2) (x : X) (_ : x ∈ tsupport v) :
      ‖iteratedFDeriv ℝ l (first v) x‖ ≤ (A+T) * (b ^ (m+3))⁻¹ * E := by
    unfold v
    rw [first_jet hc hb hw' hi]
    refine (ha w μ b E hw' hi hE he hμ hd hb hb' σ hσ _ hl x).trans ?_
    gcongr
    exact le_add_of_nonneg_right hT
  have h₂ (l : ℕ) (hl : l ≤ 1) (x : X) (_ : x ∈ tsupport v) :
      ‖iteratedFDeriv ℝ l (second v) x‖ ≤ (A+T) * (b ^ (m+3))⁻¹ * E := by
    unfold v
    rw [second_jet hc hb hw' hi]
    refine (ht w μ b E hw' hi hE he hμ hd hb hb' σ hσ _ hl x).trans ?_
    gcongr
    exact le_add_of_nonneg_left hA
  obtain ⟨z, hr, hz⟩ := classical_extension v hv htv (by positivity) h₁ h₂
  exact ⟨z, hz.trans_eq (by unfold C; ring), v, hv, shell_compact htv, hr,
    far_agrees hc hb hw' hi hp hs σ⟩

end Curvature.Extension.Classical.Interior
