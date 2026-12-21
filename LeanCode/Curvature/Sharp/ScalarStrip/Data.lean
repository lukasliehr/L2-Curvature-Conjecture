import Curvature.Sharp.ScalarStrip.Line
import Curvature.Sobolev.ThreeSmooth

/-!
# Scalar jet hypotheses in a specified coordinate basis

The continuous covector field extends the differential of the
square from the interior. No ambient smooth extension at either
cap is required. The same hypotheses apply to array lengths.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sharp.ScalarStrip

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {e : Fin 3 → V} {h Z : V → ℝ} {a b : ℝ}

/-- The differential data are specified in the equally weighted
Cartesian slots, including the time slot on a strip. -/
structure Data (S : Set V) (e : Fin 3 → V) (h Z : V → ℝ) : Prop where
  continuous : ContinuousOn h S
  control : ContinuousOn Z S
  nonneg : ∀ x ∈ S, 0 ≤ h x
  control_nonneg : ∀ x ∈ S, 0 ≤ Z x
  jet : ∀ i, ∃ d : V → ℝ, ContinuousOn d S ∧ ∀ x ∈ interior S,
    (∃ J : V →L[ℝ] ℝ, HasFDerivAt (fun y => h y ^ 2) J x ∧ J (e i) = d x) ∧
    |d x| ≤ 2*h x*Z x

namespace Data
variable (H : Data S e h Z)
include H

theorem line {l : ℝ → V} (i : Fin 3) (hd : ∀ t, HasDerivAt l (e i) t)
    (hs : MapsTo l (Icc a b) S) (hi : MapsTo l (Ioo a b) (interior S)) :
    ∃ d, Line a b (h ∘ l) (Z ∘ l) d := by
  obtain ⟨d,hc,he⟩ := H.jet i
  have hl : ContinuousOn l (Icc a b) := fun t _ => (hd t).continuousAt.continuousWithinAt
  refine ⟨d ∘ l,H.continuous.comp hl hs,H.control.comp hl hs,hc.comp hl hs,
    fun _ hu => H.nonneg _ (hs hu),fun _ hu => H.control_nonneg _ (hs hu),?_,
    fun _ hu => (he _ (hi hu)).2⟩
  intro t ht
  obtain ⟨J,hJ,hval⟩ := (he _ (hi ht)).1
  change HasDerivAt _ (d (l t)) t
  rw [← hval]
  exact hJ.comp_hasDerivAt t (hd t)

theorem increment {l : ℝ → V} (i : Fin 3) (hd : ∀ t, HasDerivAt l (e i) t)
    (hs : MapsTo l (Icc a b) S) (hi : MapsTo l (Ioo a b) (interior S)) (hab : a ≤ b) :
    |h (l b) - h (l a)| ≤ ∫ u in Icc a b, Z (l u) :=
  (H.line i hd hs hi).choose_spec.increment hab

theorem fourth {l : ℝ → V} (i : Fin 3) (hd : ∀ t, HasDerivAt l (e i) t)
    (hs : MapsTo l (Icc a b) S) (hi : MapsTo l (Ioo a b) (interior S))
    (hab : 1 ≤ b-a) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖h (l t) ^ 4‖ₑ ≤
      ∫⁻ u in Icc a b, ‖h (l u) ^ 3 * (h (l u) + 4*Z (l u))‖ₑ := by
  obtain ⟨d,hD⟩ := H.line i hd hs hi
  let f (u) := h (l u) ^ 4 + 4*h (l u)^3*Z (l u)
  have hc : ContinuousOn f (Icc a b) :=
    (hD.continuous.pow 4).add ((continuousOn_const.mul (hD.continuous.pow 3)).mul hD.control)
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have := H.nonneg _ (hs hu)
    have := H.control_nonneg _ (hs hu)
    change 0 ≤ f u
    unfold f
    positivity
  rw [Real.enorm_of_nonneg (by positivity)]
  refine (ENNReal.ofReal_le_ofReal (hD.fourth hab ht)).trans ?_
  change ENNReal.ofReal (∫ u in Icc a b, f u) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hn]
  refine lintegral_mono fun u => ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((show f u = h (l u)^3 * (h (l u) + 4*Z (l u)) from by unfold f; ring).trans_le (le_abs_self _))

end Data

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gradient (e : Fin 3 → V) (D : V → V →L[ℝ] E) (x : V) : Sobolev.Gradient 3 E :=
  WithLp.toLp 2 fun i => D x (e i)

theorem array {F : V → E} {D : V → V →L[ℝ] E} (e : Fin 3 → V)
    (hf : ContinuousOn F S) (hc : ContinuousOn D S)
    (hd : ∀ x ∈ interior S, HasFDerivAt F (D x) x) :
    Data S e (fun x => ‖F x‖) (fun x => ‖gradient e D x‖) := by
  have hg : ContinuousOn (gradient e D) S :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => E)).comp_continuousOn
      (continuousOn_pi.mpr fun _ => hc.clm_apply continuousOn_const)
  refine ⟨hf.norm,hg.norm,fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,fun i =>
    ⟨fun x => 2 * ⟪F x,D x (e i)⟫,
      continuousOn_const.mul (hf.inner (hc.clm_apply continuousOn_const)),?_⟩⟩
  intro x hx
  refine ⟨⟨_,(hd x hx).norm_sq,?_⟩,?_⟩
  · simp [innerSL_apply_apply]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (gradient e D x) i) (norm_nonneg _)))
      (by norm_num)

end Curvature.Sharp.ScalarStrip
