import Curvature.Sobolev.Morrey.Weak
import Curvature.Sobolev.Morrey.Oscillation
import Curvature.Extension.Ball.Density

/-!
# Morrey's estimate in Euclidean space and on balls

Lemma 4.32 (`st:fourier:morrey`). The estimates retain the two separate
sizes of the default extension and also give the bound in terms of its
operator norm and the original ordered-array norm.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev.Morrey

open Curvature.Extension.Ball.Density

variable {d : ℕ} {p R : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u v : Domain d → E} {s : Set (Domain d)} {A B : ℝ≥0∞}

/-- Extended pointwise supremum, also defined on the empty domain. -/
def supSize (s : Set (Domain d)) (v : Domain d → E) := ⨆ x ∈ s, ‖v x‖ₑ

def seminorm (s : Set (Domain d)) (α : ℝ) (v : Domain d → E) :=
  ⨆ x ∈ s, ⨆ y ∈ s, ⨆ _ : x ≠ y, ‖v x - v y‖ₑ / ENNReal.ofReal (‖x-y‖ ^ α)

theorem Bounds.sup (h : Bounds s p v A B) :
    supSize s v ≤ ENNReal.ofReal (unitVolume d ^ (-1 / p)) * A +
      ENNReal.ofReal (constant d p) * B :=
  iSup₂_le fun x hx ↦ h.1 x hx

theorem Bounds.mono (h : Bounds s p v A B) {t : Set (Domain d)} (hs : t ⊆ s)
    {A' B' : ℝ≥0∞} (ha : A ≤ A') (hb : B ≤ B') : Bounds t p v A' B' :=
  ⟨fun _ hx ↦ (h.1 _ (hs hx)).trans (add_le_add (mul_le_mul_right ha _)
    (mul_le_mul_right hb _)),
    fun _ hx _ hy ↦ (h.2 _ (hs hx) _ (hs hy)).trans (mul_le_mul_right hb _)⟩

variable [NeZero d]

theorem Bounds.holder (h : Bounds s p v A B) (hp : (d : ℝ) < p) :
    seminorm s (exponent d p) v ≤ ENNReal.ofReal (holderConstant d p) * B := by
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦ ?_
  have hpos := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) (exponent d p)
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mpr
  rw [mul_right_comm, ← ENNReal.ofReal_mul (holderConstant_nonneg hp)]
  exact h.2 _ hx _ hy

theorem Bounds.combined (h : Bounds s p v A B) (hp : (d : ℝ) < p)
    {L : ℝ≥0∞} (hl : A + B ≤ L) :
    seminorm s (exponent d p) v ≤ ENNReal.ofReal (holderConstant d p) * L ∧
    supSize s v ≤ ENNReal.ofReal (max (unitVolume d ^ (-1 / p)) (constant d p)) * L := by
  refine ⟨(h.holder hp).trans (mul_le_mul_right (le_add_self.trans hl) _), ?_⟩
  apply h.sup.trans
  apply le_trans _ (mul_le_mul_right hl _)
  rw [mul_add]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

theorem exponent_three_four : exponent 3 4 = 1 / 4 := by norm_num [exponent]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : Domain d}
    {g : Domain d → Gradient d E}

/-- The whole-space estimates restricted to the ball. The tuple `G` is
the weak gradient of the fixed extension, and the same representative
works for both estimates. -/
theorem on_ball (hp : (d : ℝ) < p) (hR : 0 < R)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (ball c R)))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (ball c R)))
    (hw : HasWeakGradient (BallApprox.domain c R) u g) :
    let χ := Cutoff.standard d
    let P := ENNReal.ofReal p
    let μ := volume.restrict (ball c R)
    let w := χ.extend c R u
    ∃ (G : Domain d → Gradient d E) (v : Domain d → E),
      HasWeakGradient ⊤ w G ∧ MemLp w P ∧ MemLp G P ∧
      ContinuousOn v (ball c R) ∧ v =ᵐ[μ] u ∧
      Bounds (ball c R) p v (eLpNorm w P volume) (eLpNorm G P volume) ∧
      eLpNorm w P volume + eLpNorm G P volume ≤
        ENNReal.ofReal (χ.M₁ R P) * (eLpNorm u P μ + eLpNorm g P μ) ∧
      ∀ z, ContinuousOn z (ball c R) → z =ᵐ[μ] u → EqOn z v (ball c R) := by
  let χ := Cutoff.standard d
  let P := ENNReal.ofReal p
  let w := χ.extend c R u
  have hd : OrderedData (BallApprox.domain c R) 1 P u g 0 :=
    ⟨hu,hg,MemLp.zero,fun _ ↦ hw,fun h ↦ by omega⟩
  obtain ⟨G,T,hG,hb⟩ := χ.ordered_extension hR (p_ge_one hp) ENNReal.ofReal_lt_top
    (by norm_num) hd
  have hw' : MemLp w P := by simpa using hG.value
  have hg' : MemLp G P := by simpa using hG.first
  obtain ⟨v,hv,he,hm,_⟩ := whole hp hw' hg' (hG.gradient le_rfl)
  have he' : v =ᵐ[volume.restrict (ball c R)] u := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_ball] with x hx h'
    exact hx.trans (χ.agrees c R u (ball_subset_closedBall h'))
  refine ⟨G,v,hG.gradient le_rfl,hw',hg',hv.continuousOn,he',
    hm.mono (subset_univ _) le_rfl le_rfl, ?_, ?_⟩
  · simpa only [orderedSize, TopologicalSpace.Opens.coe_top, Measure.restrict_univ, le_refl,
      ite_true, show ¬ (2 : ℕ) ≤ 1 by decide, ite_false, add_zero, Cutoff.bound, one_ne_zero,
      BallApprox.domain] using! hb
  · exact fun z hz hz' ↦ Measure.eqOn_open_of_ae_eq (hz'.trans he'.symm)
      isOpen_ball hz hv.continuousOn

end Curvature.Sobolev.Morrey
