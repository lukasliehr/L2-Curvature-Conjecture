import Curvature.Calculus.Interval
import Curvature.Calculus.TimeIntegral
import Curvature.Coulomb.Window.Evaluation
import Curvature.LowReference.SmoothFields
import Curvature.Recovery.LapseStep.Pointwise
import Curvature.Recovery.LapseStep.Uniform

/-!
# Primitives in time with values in the coordinate spaces

For Proposition `st:classical-lapse:jets`. A family on `[a,b] × ℝ³` that is bounded together with
its time derivative is Lipschitz, hence continuous in time. If the time derivative is a path of
order r, then the family is a path of order `r + 1`. Indeed the integral of the derivative in the
space itself has the right values at every point, since the evaluations at points commute with
integrals.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Recovery.LapseStep

open Bel (ChartPoint ChartSmooth)
open Connection.Buffer (Cb H)
open Coulomb.Window (BoundedPath LebesguePath SobolevPath evaluation orderZero)
open LowReference (spacePartial timeDerivative window)
open Sobolev (Gradient axis classicalGradient)
open Weighted (X)

local notation "PathOn" => Connection.Buffer.Path

variable {a b : ℝ}

section Abstract

variable {Y V ι : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A Lipschitz map is a path of order zero. -/
theorem path_zero (hab : a < b) {F : ℝ → Y} {M : ℝ}
    (h : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖F t - F s‖ ≤ M * |t - s|) : PathOn a b 0 F := by
  rw [Connection.Buffer.Path, if_neg hab.ne]
  refine contDiffOn_zero.mpr (LipschitzOnWith.continuousOn (K := M.toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_))
  rw [dist_eq_norm, Real.dist_eq]
  exact (h t ht s hs).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (abs_nonneg _))

/-- The primitive of a path of order r is a path of order `r + 1`. Its values are identified by
the bounded functionals `L x`. -/
theorem primitive_path [CompleteSpace Y] [CompleteSpace V] (L : ι → Y →L[ℝ] V) (hab : a < b)
    {r : ℕ} {F : ℝ → Y} (hF : PathOn a b r F) {f : ℝ → ι → V} (e : Y) (he : ∀ x, L x e = f a x)
    (hd : ∀ x, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => f s x) (L x (F t)) (Icc a b) t) :
    ∃ P : ℝ → Y, PathOn a b (r + 1 : ℕ) P ∧ ∀ t ∈ Icc a b, ∀ x, L x (P t) = f t x := by
  rw [Connection.Buffer.Path, if_neg hab.ne] at hF
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hc := hF.continuousOn
  have h := (Time.interval_primitive hab hc ha).2.2
  refine ⟨fun t => e + ∫ s in a..t, (Icc a b).indicator F s, ?_, fun t ht x => ?_⟩
  · have h₁ (t : ℝ) (ht : t ∈ Icc a b) := (h t ht).1.const_add e
    have hu := uniqueDiffOn_Icc hab
    rw [Connection.Buffer.Path, if_neg hab.ne]
    have h₂ := (contDiffOn_succ_iff_derivWithin (n := (r : ℕ∞ω)) (𝕜 := ℝ) hu).mpr
      ⟨fun t ht => (h₁ t ht).differentiableWithinAt, fun h => absurd h (by simp),
        hF.congr fun t ht => (h₁ t ht).derivWithin (hu t ht)⟩
    exact mod_cast h₂
  · have h₁ := Time.interval_linear (L x) hc ha ht
    have h₂ := Time.interval_increment (fun s hs => (hd x s hs).continuousWithinAt)
      ((L x).continuous.comp_continuousOn hc)
      (fun s hs => (hd x s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) ha ht
    rw [map_add, h₁, he, ← h₂]
    abel

end Abstract

section Bounded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f f' : ℝ → X → V}

/-- Bounded functions with a bounded time derivative are continuous in time with values in
`C_b`. -/
theorem bounded_zero (hab : a < b) (hc : ∀ t ∈ Icc a b, Continuous (f t))
    (hd : ∀ x, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => f s x) (f' t x) (Icc a b) t)
    (h : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ C)
    (h' : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, ‖f' t x‖ ≤ C) : BoundedPath a b 0 0 f := by
  classical
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  let F (t : ℝ) : X →ᵇ V := if ht : t ∈ Icc a b then
    BoundedContinuousFunction.ofNormedAddCommGroup (f t) (hc t ht) C (hC t ht) else 0
  have hF (t : ℝ) (ht : t ∈ Icc a b) (x : X) : F t x = f t x := by
    simp only [F, dif_pos ht]
    rfl
  refine ⟨fun t => orderZero V (F t), Coulomb.Window.path_linear ?_ _, fun t ht => funext (hF t ht)⟩
  refine path_zero hab (M := D) fun t ht s hs => ?_
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD a ha 0)
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hD₀ (abs_nonneg _))).mpr fun x => ?_
  rw [BoundedContinuousFunction.sub_apply, hF t ht, hF s hs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hd x) (fun u hu => hD u hu x)
    (convex_Icc a b) hs ht

/-- The primitive rule in `C_b`. -/
theorem bounded_primitive [CompleteSpace V] (hab : a < b) {r : ℕ}
    (hd : ∀ x, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => f s x) (f' t x) (Icc a b) t)
    (h₀ : BoundedPath a b 0 0 f) (h : BoundedPath a b r 0 f') :
    BoundedPath a b (r + 1 : ℕ) 0 f := by
  obtain ⟨E, -, hE⟩ := h₀
  obtain ⟨F, hF, he⟩ := h
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  obtain ⟨P, hP, h⟩ := primitive_path (evaluation 0) hab hF (f := f) (E a)
    (fun x => congrFun (hE a ha) x) fun x t ht => by
      have h₁ : evaluation 0 x (F t) = f' t x := congrFun (he t ht) x
      rw [h₁]
      exact hd x t ht
  exact ⟨P, hP, fun t ht => funext (h t ht)⟩

end Bounded

section Square

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Square integrable functions with a time derivative bounded in `L²` are continuous in time with
values in `L²`. -/
theorem lebesgue_zero (hab : a < b) {f : ChartPoint → V} (hf : ChartSmooth (window a b) f)
    (h : ∀ t ∈ Icc a b, MemLp (fun x => f (t,x)) 2 volume)
    (h' : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, MemLp (fun x => timeDerivative a b f (t,x)) 2 volume ∧
      lpNorm (fun x => timeDerivative a b f (t,x)) 2 volume ≤ C) :
    LebesguePath 2 a b 0 fun t x => f (t,x) := by
  classical
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨C, hC₀, hC⟩ := h'
  let F (t : ℝ) : Lp V 2 (volume : Measure X) := if ht : t ∈ Icc a b then (h t ht).toLp _ else 0
  have hF (t : ℝ) (ht : t ∈ Icc a b) : F t = (h t ht).toLp _ := dif_pos ht
  refine ⟨F, path_zero hab (M := C) fun t ht s hs => ?_, fun t ht => ?_⟩
  · have hc := ((LowReference.smooth_iff hab).mp hf).continuousOn
    have hc' := ((LowReference.smooth_iff hab).mp (LowReference.smooth_time hab hf)).continuousOn
    have h₁ := (Calculus.time_integral (A := fun t x => f (t,x))
      (B := fun t x => timeDerivative a b f (t,x)) isOpen_univ hc hc'
      (fun x _ u hu => (LowReference.time_derivative hab hf (Ioo_subset_Icc_self hu) x).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)) (Or.inl rfl) hC₀
      (fun u hu => by rw [Measure.restrict_univ]; exact hC u hu) ht hs)
    rw [Measure.restrict_univ] at h₁
    rw [hF t ht, hF s hs, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm h₁.1.aestronglyMeasurable]
    exact h₁.2
  · rw [hF t ht]
    exact (h t ht).coeFn_toLp

/-- Families that are bounded in every `H^m` together with their time derivatives are continuous in
time with values in every `H^m`. -/
theorem sobolev_zero (hab : a < b) (m : ℕ) {f : ChartPoint → V} (hf : ChartSmooth (window a b) f)
    (h : ∀ m, UniformSobolev (Icc a b) m fun t x => f (t,x))
    (h' : ∀ m, UniformSobolev (Icc a b) m fun t x => timeDerivative a b f (t,x)) :
    SobolevPath a b 0 m fun t x => f (t,x) := by
  letI := FiniteDimensional.complete ℝ V
  have hs : ∀ t ∈ Icc a b, ContDiff ℝ ∞ fun x : X => f (t,x) := fun t ht =>
    LowReference.slice_smooth hf ht
  have h₀ : LebesguePath 2 a b 0 fun t x => f (t,x) := by
    obtain ⟨C, -, hC⟩ := (h 0).lebesgue
    exact lebesgue_zero hab hf (fun t ht => (hC t ht).1) (h' 0).lebesgue
  induction m generalizing f with
  | zero =>
    refine sobolev_of_derivs hs fun α hα => h₀.congr fun t _ => ?_
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hα), Mixed.derivs_zero]
  | succ m ih =>
    refine sobolev_step hs h₀ fun i => ?_
    have h₁ := LowReference.smooth_partial hab hf i
    have h₂ (m : ℕ) : UniformSobolev (Icc a b) m fun t x => spacePartial i f (t,x) :=
      (h (m + 1)).deriv hs i
    have h₃ (m : ℕ) : UniformSobolev (Icc a b) m fun t x =>
        timeDerivative a b (spacePartial i f) (t,x) :=
      ((h' (m + 1)).deriv (fun t ht => LowReference.slice_smooth (LowReference.smooth_time hab hf)
        ht) i).congr fun t ht => funext fun x => LowReference.time_partial hab hf ⟨ht, mem_univ x⟩ i
    obtain ⟨C, -, hC⟩ := (h₂ 0).lebesgue
    exact ih h₁ h₂ h₃ (fun t ht => LowReference.slice_smooth h₁ ht)
      (lebesgue_zero hab h₁ (fun t ht => (hC t ht).1) (h₃ 0).lebesgue)

/-- The primitive rule in `H^m`. -/
theorem sobolev_primitive (hab : a < b) {r : ℕ} (m : ℕ) {f f' : ℝ → X → V}
    (hc : ∀ t ∈ Icc a b, Continuous (f t)) (hc' : ∀ t ∈ Icc a b, Continuous (f' t))
    (hd : ∀ x, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => f s x) (f' t x) (Icc a b) t)
    (h₀ : SobolevPath a b 0 (m + 2) f) (h : SobolevPath a b r (m + 2) f') :
    SobolevPath a b (r + 1 : ℕ) m f := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨E, -, hE⟩ := h₀
  obtain ⟨F, hF, he⟩ := h
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hv {u : H (m + 2) V} {g : X → V} (hg : Continuous g) (h : H.value (m + 2) u =ᵐ[volume] g) :
      Cb.field (H.embedding m u) = g :=
    (Continuous.ae_eq_iff_eq volume (Cb.regular _).continuous hg).mp ((H.embedding_ae u).trans h)
  obtain ⟨P, hP, h⟩ := primitive_path
    (fun x => (evaluation m x).comp (H.embedding m : H (m + 2) V →L[ℝ] Cb m V)) hab hF (f := f)
    (E a) (fun x => congrFun (hv (hc a ha) (hE a ha)) x) fun x t ht => by
      have h₁ : ((evaluation m x).comp (H.embedding m : H (m + 2) V →L[ℝ] Cb m V)) (F t) = f' t x :=
        congrFun (hv (hc' t ht) (he t ht)) x
      rw [h₁]
      exact hd x t ht
  have h₂ : SobolevPath a b (r + 1 : ℕ) (m + 2) f := by
    refine ⟨P, hP, fun t ht => (H.embedding_ae (P t)).symm.trans (.of_forall fun x => ?_)⟩
    exact h t ht x
  exact h₂.mono (by omega)

end Square

end Curvature.Recovery.LapseStep
