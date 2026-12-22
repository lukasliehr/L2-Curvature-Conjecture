import Curvature.Angular.Segment
import Curvature.Geometry.LocalInverse

/-!
# Calculus on open sets and segments

Lemma `st:xb-115:calculus`. The second derivative is the derivative of the
map `x ↦ fderiv ℝ F x`, with the newest direction first. The first derivative
formulas are used in a neighbourhood and differentiated once more. The local
inverse is a restriction of the one from the inverse function theorem.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.AngularCutoff.Calculus

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Set E} {V : Set F} {x : E}

theorem near (hU : IsOpen U) (hx : x ∈ U) {f : E → F} (hf : ContDiffOn ℝ 2 f U) :
    DifferentiableAt ℝ (fderiv ℝ f) x ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ⟨((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero,
    (hU.eventually_mem hx).mono fun _ hy =>
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero⟩

/-- Chain rule, assuming only differentiability at the indicated points. -/
theorem chain_first {f : E → F} {g : F → G} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (g ∘ f) x v = fderiv ℝ g (f x) (fderiv ℝ f x v) :=
  DFunLike.congr_fun (fderiv_comp x hg hf) v

/-- Second chain rule for `C²` maps between open sets. -/
theorem chain_second (hU : IsOpen U) (hV : IsOpen V) {f : E → F} {g : F → G}
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V) (hm : MapsTo f U V) (hx : x ∈ U)
    (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x u v =
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u v) := by
  obtain ⟨hf₂, hf₁⟩ := near hU hx hf
  obtain ⟨hg₂, hg₁⟩ := near hV (hm hx) hg
  have hc := hf₁.self_of_nhds.continuousAt
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf₁, hc.eventually hg₁] with y hy hy'
    exact fderiv_comp y hy' hy
  have h₁ : DifferentiableAt ℝ (fun y => fderiv ℝ g (f y)) x := hg₂.comp x hf₁.self_of_nhds
  rw [he.fderiv_eq, fderiv_clm_comp h₁ hf₂, fderiv_fun_comp x hg₂ hf₁.self_of_nhds, add_comm]
  rfl

/-- Product rule for a continuous bilinear map, assuming only
differentiability at the point. -/
theorem product_first (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => B (f y) (g y)) x v =
      B (fderiv ℝ f x v) (g x) + B (f x) (fderiv ℝ g x v) := by
  have h := (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv
  rw [h, add_comm]
  rfl

/-- Second product rule for `C²` factors on an open set. -/
theorem product_second (hU : IsOpen U) (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) (hx : x ∈ U) (u v : E) :
    fderiv ℝ (fderiv ℝ fun y => B (f y) (g y)) x u v =
      B (fderiv ℝ (fderiv ℝ f) x u v) (g x) + B (fderiv ℝ f x v) (fderiv ℝ g x u) +
        B (fderiv ℝ f x u) (fderiv ℝ g x v) + B (f x) (fderiv ℝ (fderiv ℝ g) x u v) := by
  obtain ⟨hf₂, hf₁⟩ := near hU hx hf
  obtain ⟨hg₂, hg₁⟩ := near hU hx hg
  have hP : DifferentiableAt ℝ (fderiv ℝ fun y => B (f y) (g y)) x := by
    have h : ContDiffOn ℝ 2 (fun y => B (f y) (g y)) U :=
      (B.contDiff.comp_contDiffOn hf).clm_apply hg
    exact (near hU hx h).1
  have ev {T : E → E →L[ℝ] F} (hT : DifferentiableAt ℝ T x) (w : E) :
      DifferentiableAt ℝ (fun y => T y w) x ∧
        fderiv ℝ (fun y => T y w) x u = fderiv ℝ T x u w :=
    ⟨hT.clm_apply (differentiableAt_const w), by
      rw [fderiv_clm_apply hT (differentiableAt_const w)]; simp⟩
  have ev' {T : E → E →L[ℝ] G} (hT : DifferentiableAt ℝ T x) (w : E) :
      DifferentiableAt ℝ (fun y => T y w) x ∧
        fderiv ℝ (fun y => T y w) x u = fderiv ℝ T x u w :=
    ⟨hT.clm_apply (differentiableAt_const w), by
      rw [fderiv_clm_apply hT (differentiableAt_const w)]; simp⟩
  have hl : fderiv ℝ (fderiv ℝ fun y => B (f y) (g y)) x u v =
      fderiv ℝ (fun y => fderiv ℝ (fun y => B (f y) (g y)) y v) x u := by
    rw [fderiv_clm_apply hP (differentiableAt_const v)]
    simp
  have he : (fun y => fderiv ℝ (fun y => B (f y) (g y)) y v) =ᶠ[𝓝 x]
      fun y => B (fderiv ℝ f y v) (g y) + B (f y) (fderiv ℝ g y v) := by
    filter_upwards [hf₁, hg₁] with y hy hy'
    exact product_first B hy hy' v
  have hf₀ := hf₁.self_of_nhds
  have hg₀ := hg₁.self_of_nhds
  have d₁ : DifferentiableAt ℝ (fun y => B (fderiv ℝ f y v) (g y)) x :=
    (B.hasFDerivAt_of_bilinear (ev hf₂ v).1.hasFDerivAt hg₀.hasFDerivAt).differentiableAt
  have d₂ : DifferentiableAt ℝ (fun y => B (f y) (fderiv ℝ g y v)) x :=
    (B.hasFDerivAt_of_bilinear hf₀.hasFDerivAt (ev' hg₂ v).1.hasFDerivAt).differentiableAt
  rw [hl, he.fderiv_eq, fderiv_fun_add d₁ d₂, _root_.add_apply,
    product_first B (ev hf₂ v).1 hg₀, product_first B hf₀ (ev' hg₂ v).1, (ev hf₂ v).2,
    (ev' hg₂ v).2]
  abel

/-- The segment integral for a `C¹` map near a closed segment. -/
theorem segment [FiniteDimensional ℝ F] (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    {v : E} (hs : ∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∈ U) :
    IntervalIntegrable (fun s : ℝ => fderiv ℝ f (x + s • v) v) volume 0 1 ∧
      f (x + v) - f x = ∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • v) v :=
  Angular.segment_integral hU hs hf

/-- The local inverse on open neighbourhoods inside the given open set. -/
theorem local_inverse [FiniteDimensional ℝ E] (hU : IsOpen U) {a : E} (ha : a ∈ U)
    {f : E → F} {n : ℕ∞} (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f U)
    (hi : Function.Bijective (fderiv ℝ f a)) :
    ∃ (U₀ : Set E) (V₀ : Set F) (g : F → E), IsOpen U₀ ∧ U₀ ⊆ U ∧ a ∈ U₀ ∧
      IsOpen V₀ ∧ f a ∈ V₀ ∧ BijOn f U₀ V₀ ∧ BijOn g V₀ U₀ ∧ InvOn g f U₀ V₀ ∧
      ContDiffOn ℝ n g V₀ := by
  obtain ⟨e, he, hs, hU', -, hd⟩ := smoothLocalInverse_of_linearEquiv hU ha hf
    (by exact_mod_cast hn) (L := LinearEquiv.ofBijective (fderiv ℝ f a).toLinearMap hi) rfl
  subst he
  exact ⟨e.source, e.target, e.symm, e.open_source, hU', hs, e.open_target, e.map_source hs,
    e.bijOn, e.symm.bijOn, e.invOn, hd⟩

end Curvature.AngularCutoff.Calculus
