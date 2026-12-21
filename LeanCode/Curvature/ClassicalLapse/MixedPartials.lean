import Curvature.ClassicalLapse.MixedPartials.Interval
import Curvature.Extension.Classical.Notation
import Curvature.Geometry.AlongMap.Mixed
import Curvature.Analysis.MixedProduct.Open

/-!
# Spatial derivatives of a time increment

Part 20, `st:x3-207:mixed-partials`. The time integral is taken on
a compact segment before differentiating in any spatial coordinate.
The first statement uses only the actual continuous partials. The
second reads those partials from the project's Cartesian convention.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.ClassicalLapse
open Weighted (X Index)
open Sobolev (axis)
open Extension.Classical (classicalPartial)
open Mixed (unitIndex)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {J : Set ℝ} {D : Set X} {s t : ℝ} {x : X}

namespace Increments

/-- A family with its jointly continuous spatial partials, including
the order-zero member. Time derivatives are separate data. -/
structure Partials (J : Set ℝ) (D : Set X) (A : Index → ℝ → X → E) : Prop where
  continuous : ∀ α, ContinuousOn (fun z : ℝ × X => A α z.1 z.2) (J ×ˢ D)
  line : ∀ α i, ∀ t ∈ J, ∀ x ∈ D,
    HasLineDerivAt ℝ (A α t) (A (α + unitIndex i) t x) x (axis i)

variable {A B : Index → ℝ → X → E}

omit [CompleteSpace E] in
theorem Partials.slice (h : Partials J D A) (α : Index) (hx : x ∈ D) :
    ContinuousOn (fun u => A α u x) J :=
  (h.continuous α).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hu => ⟨hu,hx⟩)

omit [CompleteSpace E] in
theorem Partials.line_at (h : Partials J D A) (α : Index) (i : Fin 3)
    (ht : t ∈ J) {r : ℝ} (hx : x + r • axis i ∈ D) :
    HasDerivAt (fun v => A α t (x + v • axis i)) (A (α+unitIndex i) t (x+r • axis i)) r := by
  have hh := h.line α i t ht _ hx
  rw [← hh.lineDeriv]
  exact AlongMap.line_at hh.lineDifferentiableAt

theorem integral_le (hJ : OrdConnected J) (hD : IsOpen D) (hA : Partials J D A)
    (hB : Partials J D B) (hd : ∀ t ∈ interior J, ∀ x ∈ D,
      HasDerivAt (fun u => A 0 u x) (B 0 t x) t)
    (hs : s ∈ J) (ht : t ∈ J) (hle : s ≤ t) (α : Index) :
    ∀ x ∈ D, A α t x - A α s x = ∫ u in s..t, B α u x := by
  induction α using Mixed.index_induction with
  | base =>
    exact fun _ hx => integral hJ (hA.slice 0 hx) (hB.slice 0 hx) (fun u hu => hd u hu _ hx) hs ht
  | step α i ih =>
    intro x hx
    let γ := fun r : ℝ => x + r • axis i
    have hc : Continuous γ := by unfold γ; fun_prop
    have h₀ : γ 0 = x := by simp [γ]
    obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp (hD.preimage hc) 0 (show γ 0 ∈ D by rwa [h₀])
    let U := ball (0:ℝ) r
    let f := fun v u => B α u (γ v)
    let g := fun v u => B (α+unitIndex i) u (γ v)
    have hm : MapsTo (fun z : ℝ × ℝ => (z.2,γ z.1)) (U ×ˢ Icc s t) (J ×ˢ D) :=
      fun z hz => ⟨hJ.out hs ht hz.2,hu hz.1⟩
    have hlim := hasDerivWithinAt_setIntegral_compact (μ := volume) (f := f) (g := g)
      (convex_ball _ _) isCompact_Icc
      ((hB.continuous _).comp (continuous_snd.prodMk (hc.comp continuous_fst)).continuousOn hm)
      ((hB.continuous _).comp (continuous_snd.prodMk (hc.comp continuous_fst)).continuousOn hm)
      (fun v hv u h => (hB.line_at α i (hJ.out hs ht h) (x := x) (r := v)
        (hu hv)).hasDerivWithinAt) (mem_ball_self hr)
    have he : (fun v => ∫ u in Icc s t, f v u) =ᶠ[𝓝 (0:ℝ)]
        fun v => A α t (γ v) - A α s (γ v) := by
      filter_upwards [ball_mem_nhds (0:ℝ) hr] with v hv
      rw [ih _ (hu hv),integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hle]
    have hleft := (hA.line α i t ht x hx).sub (hA.line α i s hs x hx)
    have heq := hleft.unique ((hlim.hasDerivAt (ball_mem_nhds _ hr)).congr_of_eventuallyEq he.symm)
    simpa only [g,h₀,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hle] using heq

theorem mixed (hJ : OrdConnected J) (hD : IsOpen D) (hA : Partials J D A)
    (hB : Partials J D B) (hd : ∀ t ∈ interior J, ∀ x ∈ D,
      HasDerivAt (fun u => A 0 u x) (B 0 t x) t)
    (α : Index) (hx : x ∈ D) (hs : s ∈ J) (ht : t ∈ J) :
    A α t x - A α s x = (∫ u in s..t, B α u x) ∧
    HasDerivWithinAt (fun u => A α u x) (B α t x) J t := by
  have he {a b} (ha : a ∈ J) (hb : b ∈ J) : A α b x - A α a x = ∫ u in a..b, B α u x := by
    rcases le_total a b with h|h
    · exact integral_le hJ hD hA hB hd ha hb h α x hx
    · rw [intervalIntegral.integral_symm,← neg_sub]
      exact congrArg Neg.neg (integral_le hJ hD hA hB hd hb ha h α x hx)
  exact ⟨he hs ht,derivative hJ (hB.slice α hx) ht (fun _ hu => he ht hu)⟩

omit [CompleteSpace E] in
theorem of_smooth {F : ℝ → X → E} (hD : IsOpen D) (hF : ∀ u ∈ J, ContDiffOn ℝ ∞ (F u) D)
    (hc : ∀ α, ContinuousOn (fun z : ℝ × X => classicalPartial α (F z.1) z.2) (J ×ˢ D)) :
    Partials J D (fun α t => classicalPartial α (F t)) := by
  refine ⟨hc,fun α i t ht y hy => ?_⟩
  simp only [classicalPartial,← Mixed.derivs_axis,Mixed.derivs_step axis (hF t ht) hD α i hy]
  exact (((Mixed.smooth_derivs axis (hF t ht) hD α).contDiffAt
    (hD.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _

end Increments

theorem mixed_partials {F H : ℝ → X → E} (hJ : OrdConnected J) (hD : IsOpen D)
    (hsF : ∀ u ∈ J, ContDiffOn ℝ ∞ (F u) D) (hsH : ∀ u ∈ J, ContDiffOn ℝ ∞ (H u) D)
    (hcF : ∀ α, ContinuousOn (fun z : ℝ × X => classicalPartial α (F z.1) z.2) (J ×ˢ D))
    (hcH : ∀ α, ContinuousOn (fun z : ℝ × X => classicalPartial α (H z.1) z.2) (J ×ˢ D))
    (hd : ∀ t ∈ interior J, ∀ x ∈ D, HasDerivAt (fun s => F s x) (H t x) t)
    (α : Index) (hx : x ∈ D) (hs : s ∈ J) (ht : t ∈ J) :
    classicalPartial α (F t) x - classicalPartial α (F s) x =
      (∫ u in s..t, classicalPartial α (H u) x) ∧
    HasDerivWithinAt (fun u => classicalPartial α (F u) x) (classicalPartial α (H t) x) J t :=
  Increments.mixed hJ hD (Increments.of_smooth hD hsF hcF) (Increments.of_smooth hD hsH hcH)
    (fun t ht y hy => by simpa only [classicalPartial,← Mixed.derivs_axis,Mixed.derivs_zero] using hd t ht y hy) α hx hs ht

end Curvature.ClassicalLapse
