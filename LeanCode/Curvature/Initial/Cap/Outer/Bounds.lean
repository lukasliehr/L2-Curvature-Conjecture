import Curvature.Initial.Cap.Outer.Reference

/-!
# Uniform comparison of the two cap models

Lemma `st:fd096-3:outer-integrals`. The identity reference gives
small angular errors. Freezing the metric at the current point
instead yields two powers of decay for all the spatial derivatives,
as well as for the undifferentiated second form and trace.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Parabolic.Graph (Field)
open Angular (Sphere)
open RicciCoordinates (Mat)
open CapArea (Frame)
open Inversion (Seed)

def actual (G k : Field) (u : Seed) := State.output ∘ state G k u
def reference (M : Mat 3) := State.output ∘ model M

theorem reference_smooth {M : Mat 3} (hM : M ∈ admissible) :
    ContDiffOn ℝ ∞ (reference M) Ω :=
  State.smooth_output.comp (model_smooth M) (fun z _ => model_mem hM z)

structure Compare (G k : Field) (u : Seed) (C η : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (actual G k u) Ω
  flat : ∀ {w : Sphere} (b : Frame w) (x : X), x ∈ region → ∀ l : List Dir, l.length ≤ 2 →
    ‖test b l (actual G k u) (x,w.val) - test b l (reference 1) (x,w.val)‖ ≤ C*η
  frozen : ∀ {w : Sphere} (b : Frame w) (x : X), x ∈ region → ∀ l : List Dir, l.length ≤ 2 →
    ‖test b l (actual G k u) (x,w.val) - test b l (reference (G x)) (x,w.val)‖ ≤ C*η*weight x

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048

theorem comparison_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D η r : ℝ} {u : Seed} {G k : Field} {M : Mat 3} {x : X},
    Phase D η u → ContDiff ℝ ∞ G → ContDiff ℝ ∞ k → (∀ y, G y ∈ admissible) →
    M ∈ admissible → x ∈ region → 0 ≤ r → r ≤ R → JetBound G k M x r →
    (x ∈ band → D*η ≤ r) → ∀ {w : Sphere} (b : Frame w) (l : List Dir), l.length ≤ 2 →
    ‖test b l (actual G k u) (x,w.val) - test b l (reference M) (x,w.val)‖ ≤ C * r := by
  obtain ⟨B,_,hB⟩ := model_bound
  obtain ⟨C,hC,h⟩ := comparison State.open_U State.smooth_output State.closed_K State.subset_U
    (B+3*R)
  refine ⟨C*3,by linarith,?_⟩
  intro D η r u G k M x hu hg hk hG hM hx hr hr' hj hd w b l hl
  have he := state_close hu hg hk hx hr hj hd b
  have hm := hB hM b x
  rw [mul_assoc]
  refine h b ((state_smooth hu hg hk).contDiffAt (opened.mem_nhds (mem x w)))
    ((model_smooth M).contDiffAt (opened.mem_nhds (mem x w))) (hu.state_segment hG hM k x w)
    ?_ (fun a ha => (hm a ha).trans (le_add_of_nonneg_right (by positivity))) he l hl
  intro a ha
  have hh := (norm_sub_norm_le _ _).trans (he a ha)
  linarith only [hh,hm a ha,hr']

theorem JetBound.mono {G k : Field} {M : Mat 3} {x : X} {r s : ℝ}
    (h : JetBound G k M x r) (hs : r ≤ s) : JetBound G k M x s :=
  ⟨h.1.trans hs,fun a ha hb => (h.2.1 a ha hb).trans hs,fun a ha => (h.2.2 a ha).trans hs⟩

theorem compare {D B : ℝ} (hd : 1 ≤ D) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {η : ℝ} {u : Seed} {G k : Field}, η ∈ Icc 0 1 →
      Phase D η u → Geometry G k B η → Compare G k u C η := by
  let R := B + 4*D
  have hr : 1 ≤ R := by unfold R; linarith
  have hr₀ := zero_le_one.trans hr
  have hd' : D ≤ R := by unfold R; linarith
  have hb' : B ≤ R := by unfold R; linarith
  obtain ⟨C,hC,h⟩ := comparison_bound hr₀
  refine ⟨C*R,one_le_mul_of_one_le_of_one_le hC hr,?_⟩
  intro η u G k hη hU H
  have he := mul_nonneg hr₀ hη.1
  have he' := mul_le_of_le_one_right hr₀ hη.2
  have ha := mul_le_mul_of_nonneg_right hb' hη.1
  refine ⟨hU.smooth_output H.admissible H.smooth H.second,?_,?_⟩
  · intro w b x hx l hl
    rw [mul_assoc C]
    exact h hU H.smooth H.second H.admissible admissible_one hx he he'
      ((H.flat x hx).mono ha) (fun _ => mul_le_mul_of_nonneg_right hd' hη.1) b l hl
  intro w b x hx l hl
  have hw := (weight_pos x).le
  rw [mul_assoc C R,mul_assoc C]
  refine h hU H.smooth H.second H.admissible (H.admissible x) hx
    (mul_nonneg he hw) ((mul_le_of_le_one_right he (weight_le x)).trans he')
    ((H.frozen x hx).mono (mul_le_mul_of_nonneg_right ha hw)) ?_ b l hl
  intro hx'
  refine (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hd) hη.1)
    (weight_band hx')).trans ?_
  unfold R
  nlinarith only [mul_nonneg (mul_nonneg hb hη.1) hw]

end Curvature.Initial.Cap.Outer
