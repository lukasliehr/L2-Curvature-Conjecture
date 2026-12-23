import Curvature.LowReference.Prefix.Remainder
import Curvature.LowReference.Prefix.ScreensHessian

/-!
# Section derivatives of the normal derivative of the potential

For `st:fd180-2:screens`. On a level of `u_σ` the section derivative of `TU` for an entry `U` of the
potential is bounded by the norm Y of `U` and by the product of the coefficient size `Km` with the
slice norms of `dB` and `TB` of the remainder lemma.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.Lapse.Fields (leafSize_mono)
open Optical.Lapse.Framed (len len_nonneg)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open ProductSlab (gradLen)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {L : Low p} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

private theorem summands {a b c d e f g y : ℝ≥0∞} (h : a + b + (c + d + e + f + g) ≤ y) :
    a ≤ y ∧ b ≤ y ∧ d ≤ y ∧ f ≤ y :=
  ⟨(le_self_add.trans le_self_add).trans h,(le_add_self.trans le_self_add).trans h,
    ((((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans
      le_add_self).trans h,((le_add_self.trans le_self_add).trans le_add_self).trans h⟩

/-- The slice norms of the first derivatives of an entry of the potential and of their gradients,
by the sum of the slice norms of the remainder lemma. -/
theorem Record.entry_slices {y : ℝ≥0∞} (h : ∀ t ∈ Icc 0 N.S,
      N.potentialNorms (fun q => N.datum.framed.leafSize t q) ≤ y) (a : Fin 3 × Pair) :
    let D := N.datum.geometry.labelled
    let f : D.full.J × Space → ℝ := N.potentials a ∘ incl
    (∀ i t, D.norm D.full 6 (fun q => (D.setting D.full).d f q i) t ≤ y) ∧
      (∀ i t, D.norm D.full 2 (gradLen (D.setting D.full)
        fun q => (D.setting D.full).d f q i) t ≤ y) ∧
      (∀ t, D.norm D.full 6 ((D.setting D.full).T f) t ≤ y) ∧
      ∀ t, D.norm D.full 2 (gradLen (D.setting D.full) ((D.setting D.full).T f)) t ≤ y := by
  intro D f
  let B := N.datum.framed
  let U := N.potentials
  have hu : ContDiffOn ℝ ∞ (U a) (slab N.S) := N.potential_labels a
  have hd (i : Fin 3) : (fun q => (D.setting D.full).d f q i) = B.ds (U a) i ∘ incl :=
    N.datum.geometry.labelled_d hu i
  have hT : (D.setting D.full).T f = B.dT (U a) ∘ incl := N.datum.geometry.labelled_T hu
  have hn (z : ℝ≥0∞) (F : ChartPoint → ℝ) (t : D.full.J) :
      D.norm D.full z (F ∘ incl) t = eLpNorm (fun x => F (t,x)) z (B.leaf t) :=
    N.normalData.product_norm N.normalData.product.full z F t
  have hg {F : ChartPoint → ℝ} (hF : ContDiffOn ℝ ∞ F (slab N.S)) (t : D.full.J) :
      D.norm D.full 2 (gradLen (D.setting D.full) (F ∘ incl)) t = B.leafSize t 2 (B.ds F) := by
    have e := N.normalData.product_gradNorm (W := N.normalData.product.full) hF t
    rwa [ProductSlab.Framed.gradNorm,ProductSlab.herm_gradLen_real] at e
  refine ⟨fun i t => ?_,fun i t => ?_,fun t => ?_,fun t => ?_⟩
  · rw [hd,hn]
    exact (eLpNorm_mono_real fun x => Strategy.entry_le_norm (fun b => B.d U b (t,x)) (i,a)).trans
      (summands (h t t.property)).2.1
  · rw [hd]
    refine (hg (B.ds_smooth hu i) t).trans_le ((leafSize_mono t.property fun z _ => ?_).trans
      (summands (h t t.property)).2.2.1)
    exact partial_le (B.d (B.d U)) z (i,a)
  · rw [hT,hn]
    exact (eLpNorm_mono_real fun x => Strategy.entry_le_norm (fun b => B.dt U b (t,x)) a).trans
      (summands (h t t.property)).1
  · rw [hT]
    refine (hg (B.dT_smooth hu) t).trans_le ((leafSize_mono t.property fun z _ => ?_).trans
      (summands (h t t.property)).2.2.2)
    exact partial_le (B.d (B.dt U)) z a

/-- The section derivatives of `TB` on a level, by the norms Y and the coefficient size `Km`. -/
theorem WaveRecord.screen_potential_time {w : WaveChoices L} (H : WaveRecord w N) {y : ℝ≥0∞}
    {b : ℝ} (hy : ∀ a, N.datum.geometry.labelled.Y N.datum.geometry.labelled.full
      (N.potentials a ∘ incl) ≤ y) (h : ∀ t ∈ Icc 0 N.S,
        N.potentialNorms (fun q => N.datum.framed.leafSize t q) ≤ ENNReal.ofReal b)
    (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (N.phases.screen σ θ (N.datum.framed.dt N.potentials)) 2 (N.phases.face σ θ v) ≤
      18 * (y + ENNReal.ofReal (30 * w.K ^ 2 * (w.K * (μ.M * ε))) * ENNReal.ofReal b) := by
  let G := N.datum.geometry
  have hs (a : Fin 3 × Pair) : ContDiffOn ℝ ∞ (N.potentials a) (slab N.S) :=
    N.potential_labels a
  refine (G.screen_entries (fun a => N.datum.framed.dT_smooth (hs a)) fun hl a => ?_).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ (y + ENNReal.ofReal (30 * w.K ^ 2 *
      (w.K * (μ.M * ε))) * ENNReal.ofReal b) fun a _ => le_rfl).trans_eq ?_)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := N.entry_slices h a
    have hT : (G.labelled.setting G.labelled.full).T (N.potentials a ∘ incl) =
        N.datum.framed.dT (N.potentials a) ∘ incl := G.labelled_T (hs a)
    have hF := (G.levelFace σ θ v hl).time_screen H.wave.sections (fun q => (H.wave.cut.lapse q).2)
      H.wave.one_le_K H.wave.upper_coefficients
        (f := N.potentials a ∘ incl) (Framed.setting_smooth (B := N.datum.framed) (hs a))
          ENNReal.ofReal_ne_top h₁ h₂ h₃ h₄
    rw [hT] at hF
    refine hF.trans (add_le_add_left (le_trans ?_ (hy a)) _)
    exact (le_iSup (fun F : ProductSlab.Face G.labelled G.labelled.full =>
      F.derivNorm (N.potentials a ∘ incl)) (G.levelFace σ θ v hl)).trans le_add_self
  · have hc : Fintype.card (Fin 3 × Pair) = 18 := by decide
    rw [Finset.card_univ,hc,nsmul_eq_mul]
    rfl

end Curvature.NormalRecord
