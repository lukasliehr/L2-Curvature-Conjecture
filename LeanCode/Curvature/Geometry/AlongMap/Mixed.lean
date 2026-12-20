import Curvature.Geometry.AlongMap.Directional
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Commuting continuous mixed parameter derivatives

One applies the real mean value theorem twice on a small square. Both
orders give the same four-point difference quotient, at possibly
different interior points. The proof does not use a full second derivative.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Curvature.AlongMap

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x s t : P}

theorem line_at {f : P → E} {r : ℝ} (h : LineDifferentiableAt ℝ f (x + r • s) s) :
    HasDerivAt (fun a : ℝ => f (x + a • s)) (part s f (x+r • s)) r := by
  have hh := h.hasLineDerivAt
  unfold HasLineDerivAt at hh
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [zero_add,zero_smul,add_zero,add_smul,← add_assoc] using! hh

private def quotient (f : P → ℝ) (x s t : P) (h : ℝ) :=
  ((f (x+h • s+h • t) - f (x+h • s)) - (f (x+h • t)-f x)) / h / h

private theorem quotient_comm (f : P → ℝ) (x s t : P) (h : ℝ) :
    quotient f x s t h = quotient f x t s h := by
  rw [quotient,quotient,add_right_comm x]
  ring

private theorem mean_value {f : P → ℝ} {h : ℝ} (hh : 0 < h)
    (hs : ∀ a ∈ Icc 0 h, ∀ b ∈ Icc 0 h,
      LineDifferentiableAt ℝ f (x + a • s + b • t) s)
    (ht : ∀ a ∈ Icc 0 h, ∀ b ∈ Icc 0 h,
      LineDifferentiableAt ℝ (part s f) (x + a • s + b • t) t) :
    ∃ a ∈ Icc 0 h, ∃ b ∈ Icc 0 h,
      part t (part s f) (x + a • s + b • t) = quotient f x s t h := by
  let F (a : ℝ) := f (x + a • s + h • t) - f (x + a • s)
  have hF (a) (ha : a ∈ Icc 0 h) :
      HasDerivAt F (part s f (x + a • s + h • t) - part s f (x + a • s)) a := by
    have h₀ : LineDifferentiableAt ℝ f (x+a • s) s := by
      simpa only [zero_smul,add_zero] using hs a ha 0 (left_mem_Icc.mpr hh.le)
    have h₁ := hs a ha h (right_mem_Icc.mpr hh.le)
    rw [add_right_comm] at h₁
    have hd := line_at h₁
    simp only [add_right_comm x (h • t)] at hd
    exact hd.sub (line_at h₀)
  obtain ⟨a,ha,he⟩ := exists_deriv_eq_slope F hh
    (fun a ha => (hF a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hF a (Ioo_subset_Icc_self ha)).differentiableAt.differentiableWithinAt)
  have ha' := Ioo_subset_Icc_self ha
  let G (b : ℝ) := part s f (x + a • s + b • t)
  have hG (b) (hb : b ∈ Icc 0 h) : HasDerivAt G (part t (part s f) (x + a • s + b • t)) b :=
    line_at (ht a ha' b hb)
  obtain ⟨b,hb,he'⟩ := exists_deriv_eq_slope G hh
    (fun b hb => (hG b hb).continuousAt.continuousWithinAt)
    (fun b hb => (hG b (Ioo_subset_Icc_self hb)).differentiableAt.differentiableWithinAt)
  refine ⟨a,ha',b,Ioo_subset_Icc_self hb,?_⟩
  rw [(hF a ha').deriv] at he
  rw [(hG b (Ioo_subset_Icc_self hb)).deriv] at he'
  simp only [G,zero_smul,add_zero,sub_zero] at he'
  rw [he',he]
  simp only [F,zero_smul,add_zero,sub_zero,quotient]

private theorem small_square {q : P → Prop} (hq : ∀ᶠ y in 𝓝 x, q y) (s t : P) :
    ∃ h : ℝ, 0 < h ∧ ∀ a ∈ Icc 0 h, ∀ b ∈ Icc 0 h, q (x + a • s + b • t) := by
  let F := fun z : ℝ × ℝ => x + z.1 • s + z.2 • t
  have hf : Continuous F := by unfold F; fun_prop
  have hh : ∀ᶠ z in 𝓝 0, q (F z) :=
    hf.continuousAt.eventually (by simpa only [F,Prod.fst_zero,Prod.snd_zero,
      zero_smul,add_zero] using hq)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨δ/2, by positivity, fun a ha b hb => hd (y := (a,b)) ?_⟩
  simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,
    abs_of_nonneg ha.1,abs_of_nonneg hb.1,max_lt_iff]
  constructor <;> linarith [ha.2,hb.2]

theorem MixedAt.scalar_commute {f : P → ℝ} (h : MixedAt s t f x) :
    part s (part t f) x = part t (part s f) x := by
  apply eq_of_forall_dist_le
  intro ε hε
  have H := h.left.diff.and (h.right.diff.and
    (h.left_right.diff.and (h.right_left.diff.and
      ((h.left_right.derivative.eventually (ball_mem_nhds _ (half_pos hε))).and
        (h.right_left.derivative.eventually (ball_mem_nhds _ (half_pos hε)))))))
  obtain ⟨r,hr,hq⟩ := small_square H s t
  obtain ⟨a,ha,b,hb,he⟩ := mean_value (x := x) (s := s) (t := t) (f := f) hr
    (fun i hi j hj => (hq i hi j hj).1)
    (fun i hi j hj => (hq i hi j hj).2.2.2.1)
  obtain ⟨c,hc,d,hd,he'⟩ := mean_value (x := x) (s := t) (t := s) (f := f) hr
    (fun i hi j hj => by rw [add_right_comm]; exact (hq j hj i hi).2.1)
    (fun i hi j hj => by rw [add_right_comm]; exact (hq j hj i hi).2.2.1)
  have h₁ := mem_ball.mp (hq d hd c hc).2.2.2.2.1
  have h₂ := mem_ball.mp (hq a ha b hb).2.2.2.2.2
  rw [add_right_comm,quotient_comm f x t s] at he'
  rw [he',dist_comm] at h₁
  rw [he] at h₂
  exact (dist_triangle _ (quotient f x s t r) _).trans (by linarith)

theorem part_linear {f : P → E} (h : RegularAt s f x) (l : E →L[ℝ] ℝ) :
    part s (l ∘ f) =ᶠ[𝓝 x] l ∘ part s f := by
  filter_upwards [h.diff] with y hy
  exact HasLineDerivAt.lineDeriv
    (show HasLineDerivAt ℝ (l ∘ f) (l (part s f y)) y s from
      l.hasFDerivAt.comp_hasDerivAt 0 hy.hasLineDerivAt)

theorem MixedAt.commute [FiniteDimensional ℝ E] {f : P → E} (h : MixedAt s t f x) :
    part s (part t f) x = part t (part s f) x := by
  let B := Module.finBasis ℝ E
  refine B.ext_elem fun i => ?_
  let l := (B.coord i).toContinuousLinearMap
  have hh := (h.comp l.contDiff.contDiffAt).scalar_commute
  rw [(part_germ s (part_linear h.right l)).eq_of_nhds,
    (part_germ t (part_linear h.left l)).eq_of_nhds,
    (part_linear h.left_right l).eq_of_nhds,
    (part_linear h.right_left l).eq_of_nhds] at hh
  exact hh

end Curvature.AlongMap
