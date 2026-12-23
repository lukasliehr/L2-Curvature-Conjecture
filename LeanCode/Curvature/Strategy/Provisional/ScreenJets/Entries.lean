import Curvature.Strategy.Provisional.ScreenJets.Curvature
import Curvature.Strategy.Provisional.ScreenJets.Derivatives

/-!
# The entries of all fields at one point

For Lemma `st:fd152-3:screen-jets`. At a point where the jets and the curvature have sum at most
`a ≤ A` the model fields of order zero are bounded by a constant `N(Λ,A)`, and the fields of order
one and all first derivatives by `Na`. The identities for the second order fields then bound every
Cartesian entry of every field by `6N⁵(1+A)a`. A `g`-orthonormal screen frame has Euclidean lengths
at most `√Λ`, which bounds the contractions.
-/

open Finset Module Set
open scoped ContDiff Manifold
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space Sphere)
open Chart (Form)
open Dispersive.Rays (TransportedDatum axis dTau mu Bb nablaL nablaP nablaP_apply betaBar)
open Optical.AngularGeometry
open Optical.BoundaryOptics (spatial)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (vsize ScreenFrame exists_frame)

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ} {x : Space}
    {Λ N a A : ℝ}

/-- The bounds of the model fields and of their derivatives at one point. -/
structure PointBound (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (t : ℝ) (x : Space)
    (Λ N a : ℝ) : Prop where
  one_le : 1 ≤ N
  le : Λ ≤ N
  pos : 0 < Λ
  nonneg : 0 ≤ a
  lower : ∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v
  upper : ∀ v : Space, T.slab.h t x v v ≤ Λ * ‖v‖^2
  curvature : curvatureLength T t x ≤ a
  zeroth : ‖zeroth (coefficients T σ θ t x)‖ ≤ N
  dzeroth : ‖fderiv ℝ (fun y => ScreenJets.zeroth (coefficients T σ θ t y)) x‖ ≤ N * a
  first : ‖first (state T σ θ t x)‖ ≤ N * a
  dfirst : ‖fderiv ℝ (fun y => ScreenJets.first (state T σ θ t y)) x‖ ≤ N * a

private theorem chain_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {g : E → F} {x : E} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) {A B : ℝ} (hA : ‖fderiv ℝ f (g x)‖ ≤ A)
    (hB : ‖fderiv ℝ g x‖ ≤ B) (h₀ : 0 ≤ A) : ‖fderiv ℝ (fun y => f (g y)) x‖ ≤ A * B := by
  rw [show (fun y => f (g y)) = f ∘ g from rfl,fderiv_comp x hf hg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) h₀)

/-- The constant is chosen from `Λ` and `A` before all data. -/
theorem exists_pointBound (h : 1 ≤ Λ) (A : ℝ) : ∃ N : ℝ, 1 ≤ N ∧
    ∀ {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) {t : ℝ}, t ∈ Icc 0 S →
      ∀ (x : Space) {a : ℝ}, a ≤ A → T.slab.n (t,x) ∈ Icc (1/2:ℝ) 1 →
      (∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v ∧ T.slab.h t x v v ≤ Λ * ‖v‖^2) →
      ‖column T σ θ t x‖ ∈ Icc (1/2:ℝ) (3/2) →
      jets T σ θ t x 2 1 + curvatureLength T t x ≤ a → PointBound T σ θ t x Λ N a := by
  obtain ⟨κ,hκ,hs⟩ := exists_state_le
  obtain ⟨C,hC,hb⟩ := exists_bounds h (κ*A)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have h₁ : 1 ≤ C*κ := one_le_mul_of_one_le_of_one_le hC hκ
  have h₂ : C*κ ≤ Λ*(C*κ) := le_mul_of_one_le_left (zero_le_one.trans h₁) h
  have h₃ : C ≤ Λ*(C*κ) := (le_mul_of_one_le_right hC₀ hκ).trans h₂
  refine ⟨Λ*(C*κ),h₁.trans h₂,fun T σ θ t ht x a ha hn hg hp hj => ?_⟩
  have hj₀ := jets_nonneg T σ θ t x 2 1
  have hc₀ := curvatureLength_nonneg T t x
  have ha₀ : 0 ≤ a := (add_nonneg hj₀ hc₀).trans hj
  have hr := coefficients_range (T := T) (σ := σ) (θ := θ) ht hn hg hp
  obtain ⟨hz,hdz,hf⟩ := hb _ hr
  obtain ⟨hs₁,hs₂⟩ := hs T σ θ t ht x
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
  have hj₁ : κ * jets T σ θ t x 2 1 ≤ κ*a :=
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hc₀).trans hj) hκ₀
  have hs₃ : ‖(state T σ θ t x).2‖ ≤ κ*a := hs₁.trans hj₁
  obtain ⟨hf₁,hf₂⟩ := hf (state T σ θ t x).2 (hs₃.trans (mul_le_mul_of_nonneg_left ha hκ₀))
  have hm : C*(κ*a) ≤ Λ*(C*κ)*a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ ha₀
  have hq := coefficients_regular (T := T) (σ := σ) (θ := θ) ht x
  refine ⟨h₁.trans h₂,le_mul_of_one_le_right (zero_le_one.trans h) h₁,one_pos.trans_le h,ha₀,
    fun v => (hg v).1,fun v => (hg v).2,(le_add_of_nonneg_left hj₀).trans hj,hz.trans h₃,?_,
    (hf₁.trans (mul_le_mul_of_nonneg_left hs₃ hC₀)).trans hm,?_⟩
  · have he : ‖fderiv ℝ (coefficients T σ θ t) x‖ ≤ κ*a :=
      (norm_fst_le (state T σ θ t x).2).trans hs₃
    exact (chain_le ((smooth_zeroth.contDiffAt (isOpen_regular.mem_nhds hq)).differentiableAt
      (by simp)) ((coefficients_smooth ht).differentiable (by simp) x) hdz he hC₀).trans hm
  · have hw : state T σ θ t x ∈ regular ×ˢ (univ : Set Small) := ⟨hq,mem_univ _⟩
    exact (chain_le ((smooth_first.contDiffAt
      ((isOpen_regular.prod isOpen_univ).mem_nhds hw)).differentiableAt (by simp))
      ((state_smooth ht).differentiable (by simp) x) hf₂ (hs₂.trans hj₁) hC₀).trans hm

/-! ### The components -/

section Components

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F × G} {y : E}

private theorem fst_le (hf : DifferentiableAt ℝ f y) :
    ‖fderiv ℝ (fun z => (f z).1) y‖ ≤ ‖fderiv ℝ f y‖ := by
  rw [hf.hasFDerivAt.fst.fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    (norm_fst_le _).trans ((fderiv ℝ f y).le_opNorm v)

private theorem snd_le (hf : DifferentiableAt ℝ f y) :
    ‖fderiv ℝ (fun z => (f z).2) y‖ ≤ ‖fderiv ℝ f y‖ := by
  rw [hf.hasFDerivAt.snd.fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    (norm_snd_le _).trans ((fderiv ℝ f y).le_opNorm v)

end Components

namespace PointBound

variable (h : PointBound T σ θ t x Λ N a)
include h

theorem zeroth_le : |nullLapse (coefficients T σ θ t x)| ≤ N ∧
    |(nullLapse (coefficients T σ θ t x))⁻¹| ≤ N ∧ ‖rayVelocity T σ θ (t,x)‖ ≤ N ∧
    ‖unit (coefficients T σ θ t x)‖ ≤ N ∧ ‖screen (coefficients T σ θ t x)‖ ≤ N := by
  have h₀ := h.zeroth
  have h₁ := (norm_snd_le (ScreenJets.zeroth (coefficients T σ θ t x))).trans h₀
  have h₂ := (norm_snd_le (ScreenJets.zeroth (coefficients T σ θ t x)).2).trans h₁
  have h₃ := (norm_snd_le (ScreenJets.zeroth (coefficients T σ θ t x)).2.2).trans h₂
  exact ⟨(norm_fst_le _).trans h₀,(norm_fst_le _).trans h₁,(norm_fst_le _).trans h₂,
    (norm_fst_le _).trans h₃,(norm_snd_le _).trans h₃⟩

theorem first_le : ‖connection (state T σ θ t x)‖ ≤ N*a ∧ ‖chi (state T σ θ t x)‖ ≤ N*a ∧
    ‖zeta (state T σ θ t x)‖ ≤ N*a ∧ ‖kappaBar (state T σ θ t x)‖ ≤ N*a ∧
    |defect (state T σ θ t x)| ≤ N*a ∧ |nu (state T σ θ t x)| ≤ N*a ∧
    |trace (state T σ θ t x)| ≤ N*a := by
  have h₀ := h.first
  have h₁ := (norm_snd_le (ScreenJets.first (state T σ θ t x))).trans h₀
  have h₂ := (norm_snd_le (ScreenJets.first (state T σ θ t x)).2).trans h₁
  have h₃ := (norm_snd_le (ScreenJets.first (state T σ θ t x)).2.2).trans h₂
  have h₄ := (norm_snd_le (ScreenJets.first (state T σ θ t x)).2.2.2).trans h₃
  have h₅ := (norm_snd_le (ScreenJets.first (state T σ θ t x)).2.2.2.2).trans h₄
  exact ⟨(norm_fst_le _).trans h₀,(norm_fst_le _).trans h₁,(norm_fst_le _).trans h₂,
    (norm_fst_le _).trans h₃,(norm_fst_le _).trans h₄,(norm_fst_le _).trans h₅,
    (norm_snd_le _).trans h₅⟩

theorem dzeroth_le (ht : t ∈ Icc 0 S) :
    ‖fderiv ℝ (fun y => nullLapse (coefficients T σ θ t y)) x‖ ≤ N*a ∧
      ‖fderiv ℝ (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ N*a := by
  have hd := (zeroth_contDiff T σ θ ht).differentiable (by simp) x
  exact ⟨(fst_le hd).trans h.dzeroth,
    (((fst_le hd.snd.snd).trans (snd_le hd.snd)).trans (snd_le hd)).trans h.dzeroth⟩

theorem dfirst_le (ht : t ∈ Icc 0 S) :
    ‖fderiv ℝ (fun y => chi (state T σ θ t y)) x‖ ≤ N*a ∧
      ‖fderiv ℝ (fun y => zeta (state T σ θ t y)) x‖ ≤ N*a ∧
      ‖fderiv ℝ (fun y => trace (state T σ θ t y)) x‖ ≤ N*a := by
  have hd := (first_contDiff T σ θ ht).differentiable (by simp) x
  have h₁ := (snd_le hd).trans h.dfirst
  have h₂ := (snd_le hd.snd).trans h₁
  have h₃ := (snd_le hd.snd.snd).trans h₂
  have h₄ := (snd_le hd.snd.snd.snd).trans h₃
  exact ⟨(fst_le hd.snd).trans h₁,(fst_le hd.snd.snd).trans h₂,
    (snd_le hd.snd.snd.snd.snd.snd).trans
      ((snd_le hd.snd.snd.snd.snd).trans h₄)⟩

end PointBound

end Curvature.Strategy.Provisional.ScreenJets
