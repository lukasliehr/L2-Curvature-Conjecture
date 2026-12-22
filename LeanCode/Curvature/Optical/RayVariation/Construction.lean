import Curvature.Optical.RayVariation.Slices

/-!
# Phase construction on an invertible ray slab

Lemma `st:fd031-1:phase-construction`. The global slice inverses form one map Y, defined for
all times and angles. The local inverse theorem with time and angle as parameters gives smooth
extensions of Y at the caps. The first integral and invertibility of the ray differential
identify the gradient of the transported seed with the momentum. Its time derivative along the
ray then gives the Hamilton-Jacobi equation.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Sphere Space ChartPlane)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

section Param

variable {I J : Set ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ × Space × Sphere → V}

theorem param_mono (h : Slab.SmoothParam Model I u) (hJ : J ⊆ I) : Slab.SmoothParam Model J u := by
  intro χ hχ t ht x hx
  obtain ⟨U,g,ho,hm,hg,he⟩ := h χ hχ t (hJ ht) x hx
  exact ⟨U,g,ho,hm,hg,he.filter_mono (nhdsWithin_mono _ (prod_mono hJ Subset.rfl))⟩

/-- Smoothness in product charts is smoothness in the charts of the angles. -/
theorem param_iff_angles :
    Slab.SmoothParam Model I u ↔ NormalizedPhase.SmoothAngles I univ u := by
  constructor
  · intro h ξ hξ t ht x w hw _
    exact Slab.product_iff.mp h (chartAt Space x) (chart_mem_maximalAtlas _) ξ hξ t ht x
      (mem_chart_source _ _) w hw
  · intro h
    refine Slab.SmoothParam.of_charts ?_
    rintro t ht ⟨x,w⟩
    exact ⟨_,Slab.product_chart (chart_mem_maximalAtlas x) (chart_mem_maximalAtlas w),
      ⟨mem_chart_source _ _,mem_chart_source _ _⟩,
      h _ (chart_mem_maximalAtlas w) t ht x w (mem_chart_source _ _) (mem_univ _)⟩

/-- Substitution of a smooth family into a seed on the angular product. -/
theorem seed_substitute {a : Space × Sphere → V}
    (ha : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,V) ∞ a) {Y : VectorFamily}
    (hY : Slab.SmoothParam Model I Y) :
    Slab.SmoothParam Model I (fun z : ℝ × Space × Sphere => a (Y z,z.2.2)) := by
  rw [param_iff_angles] at hY ⊢
  refine NormalizedPhase.SmoothAngles.substitute (k := fun z : ℝ × Space × Sphere => a z.2) ?_ hY
  intro ξ hξ t ht x w hw _
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × Model => a (z.2.1,ξ.symm z.2.2))
      {z | z.2.2 ∈ ξ.target} := by
    intro z hz
    have h₁ : ContMDiffAt 𝓘(ℝ,ℝ × Model) (𝓡 2) ∞ (fun z : ℝ × Model => ξ.symm z.2.2) z :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hξ).contMDiffAt (ξ.open_target.mem_nhds hz)).comp z
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ,ℝ × Model) 𝓘(ℝ,Space) ∞ (fun z : ℝ × Model => z.2.1) z :=
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
    exact ((ha _).comp z (h₂.prodMk h₁)).contDiffAt.contDiffWithinAt
  exact ⟨_,_,ξ.open_target.preimage (continuous_snd.comp continuous_snd),ξ.map_source hw,hc,.rfl⟩

end Param

namespace Rays

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} (R : D.Rays σ)

/-- The inverse of the ray projections, `Y(t,x,ω) = F_t(·,ω)⁻¹(x)`. -/
def Y (z : ℝ × Space × Sphere) : Space := Function.invFun (fun y => R.F (z.1,y,z.2.2)) z.2.1

/-- The transported seed `u(t,x,ω) = a_σ(Y(t,x,ω),ω)`. -/
def phase (z : ℝ × Space × Sphere) : ℝ := signed D.a σ (R.Y z,z.2.2)

variable {R} {τ l : ℝ} (h : R.Lower τ l) (hL : τ ≤ B.L) (hl : 0 < l) {t : ℝ} (ht : t ∈ Icc 0 τ)
include h hL hl ht

theorem Y_left (y : Space) (w : Sphere) : R.Y (t,R.F (t,y,w),w) = y := by
  obtain ⟨G,-,h₁,-⟩ := h.invertible hL hl ht w
  have hi : Function.Injective (fun y => R.F (t,y,w)) := Function.LeftInverse.injective h₁
  exact Function.leftInverse_invFun hi y

theorem Y_right (x : Space) (w : Sphere) : R.F (t,R.Y (t,x,w),w) = x := by
  obtain ⟨G,-,-,h₂⟩ := h.invertible hL hl ht w
  have hs : Function.Surjective (fun y => R.F (t,y,w)) := Function.RightInverse.surjective h₂
  exact Function.rightInverse_invFun hs x

theorem Y_spatial (w : Sphere) : ContDiff ℝ ∞ (fun x => R.Y (t,x,w)) := by
  obtain ⟨G,hG,h₁,-⟩ := h.invertible hL hl ht w
  have he : (fun x => R.Y (t,x,w)) = G := by
    funext x
    rw [← h₁ (R.Y (t,x,w)),Y_right h hL hl ht]
  exact he ▸ hG

omit ht in
/-- The inverse projections are jointly smooth on the slab, including the caps. -/
theorem Y_smooth : Slab.SmoothParam Model (Icc 0 τ) R.Y := by
  have hF := param_iff_angles.mp (param_mono R.smoothF (Icc_subset_Icc_right hL))
  exact param_iff_angles.mpr (hF.inverse (g := R.Y) isOpen_univ
    (fun t ht w _ => (Y_spatial h hL hl ht w).differentiable (by simp))
    (fun t ht w _ y => Y_left h hL hl ht y w) (fun t ht w _ x => Y_right h hL hl ht x w))

theorem phase_along (y : Space) (w : Sphere) : R.phase (t,R.F (t,y,w),w) = signed D.a σ (y,w) :=
  congrArg (fun x => signed D.a σ (x,w)) (Y_left h hL hl ht y w)

omit ht in
theorem phase_smooth : Slab.SmoothParam Model (Icc 0 τ) R.phase :=
  seed_substitute (Initial.SignedChart.smooth D.smooth_a σ) (Y_smooth h hL hl)

/-- The gradient of the constructed phase is the ray momentum. -/
theorem phase_momentum (y : Space) (w : Sphere) :
    NormalData.momentum R.phase t (R.F (t,y,w)) w = R.P (t,y,w) := by
  have ht' : t ∈ Icc 0 B.L := ⟨ht.1,ht.2.trans hL⟩
  have hu := ((fixed_angle (phase_smooth h hL hl) w).spatial ht).differentiable (by simp)
    (R.F (t,y,w))
  have hc := hu.hasFDerivAt.comp y (R.has_J ht' y w)
  have ha : HasFDerivAt (fun x => signed D.a σ (x,w)) (Dx (signed D.a σ) w y) y := by
    have hs : ContDiff ℝ ∞ (fun x => signed D.a σ (x,w)) :=
      ((Initial.SignedChart.smooth D.smooth_a σ).comp
        (contMDiff_id.prodMk contMDiff_const)).contDiff
    exact (hs.differentiable (by simp) y).hasFDerivAt
  have he := hc.unique (ha.congr_of_eventuallyEq
    (.of_forall fun x => phase_along h hL hl ht x w))
  have hj : Function.Injective (R.J t y w).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hn := h t ht y w v
    rw [show R.J t y w v = 0 from hv,norm_zero] at hn
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hn hl)
  have hi : Function.Surjective (R.J t y w) := LinearMap.injective_iff_surjective.mp hj
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨v,rfl⟩ := hi v
  rw [momentum_apply,R.first_integral ht' y w v]
  exact DFunLike.congr_fun he v

omit ht in
/-- The transported seed is a phase on the closed prefix. -/
theorem phase_isPhase (hτ : 0 < τ) : D.Phase σ (Icc 0 τ) R.phase := by
  have hI : Window B.L (Icc 0 τ) := ⟨τ,hτ,hL,.inl rfl⟩
  have hs := phase_smooth h hL hl
  refine ⟨hI,hs,?_,?_⟩
  · funext ⟨x,w⟩
    have he := phase_along h hL hl ⟨le_rfl,hτ.le⟩ x w
    rwa [R.initialF] at he
  intro t ht x w
  have ht' : t ∈ Icc 0 B.L := ⟨ht.1,ht.2.trans hL⟩
  let y := R.Y (t,x,w)
  have hx : R.F (t,y,w) = x := Y_right h hL hl ht x w
  have hd := (fixed_angle hs w).chain hI.unique ht
    ((R.position t ht' y w).mono (Icc_subset_Icc_right hL))
  have hc : HasDerivWithinAt (fun s => R.phase (s,R.F (s,y,w),w)) 0 (Icc 0 τ) t :=
    (hasDerivWithinAt_const t _ (signed D.a σ (y,w))).congr_of_mem
      (fun s hs => phase_along h hL hl hs y w) ht
  have he := (hI.unique t ht).eq_deriv _ hd hc
  have hm : spatialDeriv (fun z : Event => R.phase (z.1,z.2,w)) (t,R.F (t,y,w))
      (-D.Hp σ t (R.F (t,y,w)) (R.P (t,y,w))) =
        -D.H σ t (R.F (t,y,w)) (R.P (t,y,w)) := by
    refine (momentum_apply R.phase t (R.F (t,y,w)) w _).symm.trans ?_
    rw [phase_momentum h hL hl ht,inner_neg_right,D.momentum_Hp σ ht' _ (R.nonzero t ht' y w)]
  dsimp only at he
  rw [hm,← phase_momentum h hL hl ht y w,hx] at he
  exact (time_derivative hs ht x w).congr_deriv (add_neg_eq_zero.mp he)

omit ht in
/-- Lemma `st:fd031-1:phase-construction`. The inverses of the ray projections form a jointly
smooth map Y, and the seed at Y is a phase with the momentum of the rays as gradient. -/
theorem phase_construction (hτ : 0 < τ) :
    (∀ t ∈ Icc 0 τ, ∀ w, (∀ y, R.Y (t,R.F (t,y,w),w) = y) ∧ ∀ x, R.F (t,R.Y (t,x,w),w) = x) ∧
    Slab.SmoothParam Model (Icc 0 τ) R.Y ∧ D.Phase σ (Icc 0 τ) R.phase ∧
    ∀ t ∈ Icc 0 τ, ∀ y w, NormalData.momentum R.phase t (R.F (t,y,w)) w = R.P (t,y,w) :=
  ⟨fun _ ht w => ⟨fun y => Y_left h hL hl ht y w,fun x => Y_right h hL hl ht x w⟩,
    Y_smooth h hL hl,phase_isPhase h hL hl hτ,fun _ ht y w => phase_momentum h hL hl ht y w⟩

end Rays
end Curvature.Optical.NormalData
