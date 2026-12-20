import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuous coordinate derivatives under an integral

Lemma 4.7 (`st:xb-004:parameter-integral`). The order of quantifiers
places the exceptional set in the integration variable before the
parameter. Measurability of the derivative sections follows from limits
of measurable difference quotients.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Curvature.Fourier

variable {X E B : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- At-point rule in Remark 4.3(5e). -/
theorem derivative_integral_at {F D : ℝ → X → B} {g : X → ℝ} {t : ℝ} {S : Set ℝ}
    (hs : S ∈ 𝓝 t) (hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F u) μ)
    (hi : Integrable (F t) μ) (hd : AEStronglyMeasurable (D t) μ)
    (hb : ∀ᵐ y ∂μ, ∀ u ∈ S, ‖D u y‖ ≤ g y) (hg : Integrable g μ)
    (h : ∀ᵐ y ∂μ, ∀ u ∈ S, HasDerivAt (fun s => F s y) (D u y) u) :
    Integrable (D t) μ ∧ HasDerivAt (fun s => ∫ y, F s y ∂μ) (∫ y, D t y ∂μ) t :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm hi hd hb hg h

private theorem derivative_section {F : ℝ → X → B} {d : X → B}
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ)
    (hd : ∀ y, HasDerivAt (fun t => F t y) (d y) 0) : AEStronglyMeasurable d μ := by
  classical
  let Q (t : ℝ) (y : X) :=
    if AEStronglyMeasurable (F t) μ then t⁻¹ • (F t y - F 0 y) else 0
  have hQ (t : ℝ) : AEStronglyMeasurable (Q t) μ := by
    by_cases h : AEStronglyMeasurable (F t) μ
    · simp only [Q, if_pos h]
      exact (h.sub hm.self_of_nhds).const_smul _
    · simp only [Q, if_neg h]
      exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ)) hQ (.of_forall fun y => ?_)
  refine (hd y).tendsto_slope_zero.congr' ?_
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [Q, if_pos ht, zero_add]

def partialValue (G : E → X → B) (v x : E) (y : X) : B :=
  fderiv ℝ (fun z => G z y) x v

/-- Only one direction is bounded, so the derivative asserted here is a
line derivative. No bound on the other coordinate derivatives is used. -/
theorem parameter_integral {U : Set E} (hU : IsOpen U) {G : E → X → B} {g : X → ℝ} (v : E)
    (hc : ∀ y, ContDiffOn ℝ 1 (fun x => G x y) U) (hi : ∀ x ∈ U, Integrable (G x) μ)
    (hg : Integrable g μ) (hb : ∀ᵐ y ∂μ, ∀ x ∈ U, ‖partialValue G v x y‖ ≤ g y) :
    (∀ x ∈ U, Integrable (partialValue G v x) μ) ∧
    (∀ x ∈ U, HasDerivAt (fun t : ℝ => ∫ y, G (x + t • v) y ∂μ)
      (∫ y, partialValue G v x y ∂μ) 0) ∧
    ContinuousOn (fun x => ∫ y, partialValue G v x y ∂μ) U := by
  have step (x : E) (hx : x ∈ U) :
      Integrable (partialValue G v x) μ ∧
      HasDerivAt (fun t : ℝ => ∫ y, G (x + t • v) y ∂μ) (∫ y, partialValue G v x y ∂μ) 0 := by
    let l (t : ℝ) := x + t • v
    have hl : Continuous l := by unfold l; fun_prop
    have he : l 0 = x := by simp [l]
    have hn : l ⁻¹' U ∈ 𝓝 0 := (hU.preimage hl).mem_nhds (by simpa [he] using hx)
    have hm : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (G (l t)) μ :=
      eventually_of_mem hn fun _ ht => (hi _ ht).1
    have hd (y : X) (t : ℝ) (ht : l t ∈ U) : HasDerivAt (fun s => G (l s) y)
        (partialValue G v (l t) y) t := by
      have h := ((hc y).contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
      have dl : HasDerivAt l v t := by
        simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
      exact h.hasFDerivAt.comp_hasDerivAt t dl
    have hd₀ := derivative_section hm (fun y => hd y 0 (he.symm ▸ hx))
    have ht := derivative_integral_at (F := fun t => G (l t))
      (D := fun t => partialValue G v (l t)) hn hm (hi _ (he.symm ▸ hx)) hd₀
      (hb.mono fun y hy _ ht => hy _ ht) hg (.of_forall fun y t ht => hd y t ht)
    rwa [he] at ht
  refine ⟨fun x hx => (step x hx).1, fun x hx => (step x hx).2, ?_⟩
  intro x hx
  refine tendsto_integral_filter_of_dominated_convergence g
    (eventually_mem_nhdsWithin.mono fun z hz => (step z hz).1.1)
    (eventually_mem_nhdsWithin.mono fun z hz => hb.mono fun _ hy => hy z hz) hg ?_
  exact .of_forall fun y =>
    (((hc y).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := v))) x hx

end Curvature.Fourier
