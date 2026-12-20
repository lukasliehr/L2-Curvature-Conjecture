import Curvature.Calculus.ParameterODE.Solve

/-!
# Rescale the integration interval to prove joint smoothness

`st:fm043-1:parameter-ode`. Evaluation of a continuous path is continuous
linear at a fixed time. To vary the terminal time, put that time into
the coefficient and evaluate the rescaled solution at one.
-/

open Filter Metric Set Curvature.Optical Curvature.CurveIntegral
open scoped ContDiff Topology

noncomputable section

namespace Curvature.ParameterODE

variable {a b : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def stretch (a t r : ℝ) : ℝ := a + r * (t - a)

@[simp] theorem stretch_zero (a t : ℝ) : stretch a t 0 = a := by simp [stretch]

@[simp] theorem stretch_one (a t : ℝ) : stretch a t 1 = t := by simp [stretch]

theorem stretch_maps {t : ℝ} (ht : t ∈ Icc a b) :
    MapsTo (stretch a t) (Icc 0 1) (Icc a b) := by
  intro r hr
  have hn := sub_nonneg.mpr ht.1
  exact ⟨le_add_of_nonneg_right (mul_nonneg hr.1 hn), by
    unfold stretch
    linarith [mul_le_of_le_one_left hn hr.2, ht.2]⟩

theorem stretch_deriv (a t r : ℝ) : HasDerivAt (stretch a t) (t - a) r := by
  have h := (((hasDerivAt_id r).mul_const (t - a)).const_add a)
  rw [one_mul] at h
  exact h

def scaled (a t : ℝ) (A : ℝ → Y →L[ℝ] Y) (r : ℝ) :=
  (t-a) • A (stretch a t r)

theorem rescale (hab : a ≤ b) {A : ℝ → Y →L[ℝ] Y}
    (ha : ContinuousOn A (Icc a b)) (y : Y) {t : ℝ} (ht : t ∈ Icc a b) :
    solve hab A y t = solve (zero_le_one : (0 : ℝ) ≤ 1) (scaled a t A) y 1 := by
  have hsc : ContinuousOn (scaled a t A) (Icc 0 1) := (continuousOn_const (c := t-a)).smul
    (ha.comp (f := stretch a t) (by unfold stretch; fun_prop) (stretch_maps ht))
  have hi : (solve hab A y ∘ stretch a t) 0 = y := by simp [solve_initial]
  have he := solve_unique (zero_le_one : (0 : ℝ) ≤ 1) hsc hi (fun r hr =>
    (solve_derivative hab ha y _ (stretch_maps ht hr)).scomp r
      (stretch_deriv a t r).hasDerivWithinAt (stretch_maps ht))
  simpa only [Function.comp_apply, stretch_one] using he (right_mem_Icc.mpr zero_le_one)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {M : ℝ × E → Y →L[ℝ] Y}

def scaleFamily (a : ℝ) (M : ℝ × E → Y →L[ℝ] Y) (v : ℝ × ℝ × E) :=
  scaled a v.2.1 (fun t => M (t, v.2.2)) v.1

omit [CompleteSpace Y] in
theorem scaleFamily_smooth (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ (scaleFamily a M) (Icc (0 : ℝ) 1 ×ˢ Icc a b ×ˢ U) := by
  let L : ℝ × ℝ × E → ℝ × E := fun v => (stretch a v.2.1 v.1, v.2.2)
  have he : MapsTo L (Icc (0 : ℝ) 1 ×ˢ Icc a b ×ˢ U) (Icc a b ×ˢ U) :=
    fun v hv => ⟨stretch_maps hv.2.1 hv.1, hv.2.2⟩
  have hl : ContDiff ℝ ∞ L := by unfold L stretch; fun_prop
  exact (contDiffOn_fst.comp contDiffOn_snd (Set.mapsTo_snd_prod (s := Icc (0 : ℝ) 1)
    (t := Icc a b ×ˢ U)) |>.sub contDiffOn_const).smul (hm.comp hl.contDiffOn he)

omit [CompleteSpace Y] in
theorem section_on_strip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ × E → F} (hab : a < b) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ (sectionPath 0 1 f) (Icc a b ×ˢ U) := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu z.2 hz.2
  let S := Icc a b ×ˢ ball z.2 r
  have hs : S ∈ 𝓝[Icc a b ×ˢ U] z := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd.preimage_mem_nhds (ball_mem_nhds z.2 hr))]
      with y hy hy' using ⟨hy.1, hy'⟩
  have hd : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod isOpen_ball.uniqueDiffOn
  have hc : Convex ℝ S := (convex_Icc a b).prod (convex_ball _ _)
  have hm : S ⊆ Icc a b ×ˢ U := prod_mono Subset.rfl hsub
  have h := sectionPath_smooth zero_lt_one hc hd (hf.mono (prod_mono Subset.rfl hm))
  exact (h z ⟨hz.1, mem_ball_self hr⟩).mono_of_mem_nhdsWithin hs

omit [NormedSpace ℝ E] [CompleteSpace Y] in
theorem time_continuous (hm : ContinuousOn M (Icc a b ×ˢ U)) {x : E} (hx : x ∈ U) :
    ContinuousOn (fun t => M (t,x)) (Icc a b) :=
  hm.comp (f := fun t => (t,x)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ ht => ⟨ht,hx⟩)

/-- No extension of the coefficient through either endpoint is assumed. -/
theorem solve_smooth (hab : a < b) (hu : IsOpen U)
    (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U)) (y : Y) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => solve hab.le (fun t => M (t,z.2)) y z.1)
      (Icc a b ×ˢ U) := by
  have hp := section_on_strip hab hu (scaleFamily_smooth hm)
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let q := start (zero_le_one : (0 : ℝ) ≤ 1)
  let L : Path 0 1 Y →L[ℝ] Y := ContinuousMap.evalCLM ℝ t₁
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Path 0 1 Y) (F := Y) L
  have he := hL.comp_contDiffOn ((solvePath_smooth q y).comp_contDiffOn hp)
  refine he.congr fun z hz => ?_
  dsimp only [Function.comp_apply]
  rw [rescale hab.le (time_continuous hm.continuousOn hz.2) y hz.1]
  change solve zero_le_one (scaled a z.1 (fun t => M (t,z.2))) y t₁ = _
  rw [solve, extend_coe]
  rfl

end Curvature.ParameterODE
