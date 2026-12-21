import Curvature.Initial.GraphExtension.Decay.Inputs

/-!
# Ambient differentiation of a rapidly convergent pullback

The derivative is taken before restricting to the graph. Use
the derivative of the inverse map in the open image, and then
use compactness inside a fixed (derivative-dependent) radius.
This includes the initial and final faces of the closed prefix.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GraphExtension.Chart
open Parabolic.Graph (Field Label Plane Ambient speed strip slope Φ labels)
open Parabolic
open Sobolev (directional axis indices)
open Continuity (box)
open Decay (Base Fast Tail d)

variable {b c : ℝ} {g k : Field} {f : Label → ℝ} (h : Chart g k b c f)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

include h

theorem labels_deriv {w : Label} (hw : w ∈ strip (Iio c)) (v : Ambient) :
    fderiv ℝ (labels (Iio c) f) (Φ f w) v = Continuity.direction f (speed f) w v := by
  let L := labels (Iio c) f
  have hm := h.open_U.mem_nhds (h.maps hw)
  have he : L =ᶠ[𝓝 (Φ f w)] fun x => ((L x).1,Graph.horizontal x) :=
    (show ∀ᶠ x in 𝓝 (Φ f w), x ∈ U c f from hm).mono fun _ hx => Prod.ext rfl (Graph.labels_horizontal hx)
  obtain ⟨_,_,_,_,_,hd⟩ := h.rising.local_labels hw
  have hd' := (h.rising.smooth_labels.fst.contDiffAt hm).differentiableAt (by simp)
  have hh := DFunLike.congr_fun (hd'.hasFDerivAt.prodMk Graph.horizontal.hasFDerivAt).fderiv v
  exact ((DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v).trans hh).trans (Prod.ext (hd v) rfl)

theorem pull_deriv {T : Ambient → V} (hs : ContDiffOn ℝ ∞ T (U c f))
    {w : Label} (hw : w ∈ strip (Iio c)) (v : Ambient) :
    fderiv ℝ T (Φ f w) v =
      fderiv ℝ (T ∘ Φ f) w (Continuity.direction f (speed f) w v) := by
  let L := labels (Iio c) f
  have hm := h.open_U.mem_nhds (h.maps hw)
  have he : T =ᶠ[𝓝 (Φ f w)] ((T ∘ Φ f) ∘ L) :=
    (show ∀ᶠ x in 𝓝 (Φ f w), x ∈ U c f from hm).mono fun _ hx => congrArg T (Graph.labels_right hx).symm
  have hd := ((hs.comp h.rising.smooth_Φ h.maps).contDiffAt
    (h.rising.open_strip.mem_nhds hw)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (T ∘ Φ f) (L (Φ f w)) := by
    change DifferentiableAt ℝ _ (labels _ _ _)
    rwa [h.left hw]
  have hl := (h.rising.smooth_labels.contDiffAt hm).differentiableAt (by simp)
  rw [he.fderiv_eq,(hd'.hasFDerivAt.comp _ hl.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,h.labels_deriv hw]
  exact congrArg (fun z => fderiv ℝ (T ∘ Φ f) z _) (h.left hw)

theorem ambient_fast {T : Ambient → V} {a : V} (hs : ContDiffOn ℝ ∞ T (U c f))
    (hf : Fast b (T ∘ Φ f) a) :
    Fast b ((fderiv ℝ T) ∘ Φ f) 0 := by
  apply Fast.clm
  intro v
  refine h.on_open (hf.differential.clm_apply (h.direction_fast v)) ?_
  exact fun _ hw => h.pull_deriv hs hw v

theorem words {T : Ambient → V} (hs : ContDiffOn ℝ ∞ T (U c f))
    (hf : Fast b (T ∘ Φ f) 0) (l : List Ambient) :
    ContDiffOn ℝ ∞ (directional l T) (U c f) ∧ Fast b (directional l T ∘ Φ f) 0 := by
  induction l with
  | nil => exact ⟨hs,hf⟩
  | cons v l ih =>
    refine ⟨?_,(h.ambient_fast ih.1 ih.2).clm_apply (Fast.const v)⟩
    exact (ih.1.fderiv_of_isOpen h.open_U
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem rapid_of_fast {T : Ambient → V} (hs : ContDiffOn ℝ ∞ T (U c f))
    (hf : Fast b (T ∘ Φ f) 0) (j : ℕ) : Rapid b (Φ f) j T := by
  intro m
  have hh (β : Sobolev.MultiIndex 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box b,
      ‖Mixed.derivs axis β T (Φ f w)‖ ≤ C * Continuation.Weight.power (-(m:ℝ)) w.2 := by
    obtain ⟨hc,hd⟩ := h.words hs hf ((Mixed.word β).map axis)
    exact hd.base.global ((hc.comp h.rising.smooth_Φ h.maps).continuousOn.mono h.subset) m
  choose C hC hb using hh
  refine ⟨∑ β ∈ indices 3 j, C β,Finset.sum_nonneg fun _ _ => hC _,fun w hw β hβ => ?_⟩
  exact (hb β w hw).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC i) hβ) (Continuation.Weight.power_pos _ _).le)

end Curvature.Initial.GraphExtension.Chart
