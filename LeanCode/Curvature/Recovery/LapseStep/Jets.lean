import Curvature.Recovery.LapseStep.Primitive
import Curvature.Recovery.LapseStep.Result

/-!
# The normal evolution in one global chart

Proposition `st:classical-lapse:jets`. On `I × ℝ³` with `I = [0,a]` a metric, a symmetric form k and
a lapse solve the equations (F2), (F3) of `st:classical-lapse:family`. Uniform `H^m` bounds of `Dg`,
k and `Dn` give paths of every finite order in time, `g, g⁻¹, n ∈ C^r(I; C_b^m)` and
`Dg, k, Dn ∈ C^r(I; H^m)`. The uniform bounds of the rates give the case `r = 0`. If the paths of g,
`Dg` and k have order r, the lapse equation gives the paths of `g⁻¹`, n and `Dn`, the products give
the rates at order r, and the primitives of the rates have order `r + 1`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Recovery.LapseStep

open Bel (ChartPoint ChartSmooth)
open Coulomb (Mat₃)
open Coulomb.Window (BoundedPath SobolevPath)
open LowReference (spacePartial timeDerivative window)
open RicciCoordinates (coord part)
open Sobolev (Gradient axis classicalGradient)
open Terminal (components)
open Weighted (X)

/-! ### Matrices and gradients from their entries -/

section Assembly

variable {a b : ℝ} {l : ℕ∞} {m : ℕ}

/-- The matrix with one entry. -/
def entryMap (i j : Fin 3) : ℝ →L[ℝ] Mat₃ :=
  LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℝ i j)

theorem entryMap_sum (A : Mat₃) : A = ∑ i, ∑ j, entryMap i j (A i j) :=
  Matrix.matrix_eq_sum_single A

theorem sobolev_matrix {f : ℝ → X → Mat₃}
    (h : ∀ i j, SobolevPath a b l m fun t x => f t x i j) : SobolevPath a b l m f :=
  (SobolevPath.sum Finset.univ fun i _ => SobolevPath.sum Finset.univ fun j _ =>
    (h i j).linear (entryMap i j)).congr fun t _ => funext fun x => entryMap_sum (f t x)

theorem bounded_matrix {f : ℝ → X → Mat₃}
    (h : ∀ i j, BoundedPath a b l m fun t x => f t x i j) : BoundedPath a b l m f :=
  (BoundedPath.sum Finset.univ fun i _ => BoundedPath.sum Finset.univ fun j _ =>
    (h i j).linear (entryMap i j)).congr fun t _ => funext fun x => entryMap_sum (f t x)

/-- The gradient of a matrix field from the partial derivatives of the entries. -/
theorem sobolev_gradient {f : ℝ → X → Mat₃}
    (h : ∀ p i j, SobolevPath a b l m fun t x => part p (f t) x i j) :
    SobolevPath a b l m fun t => classicalGradient (f t) := by
  let T (p : Fin 3) : Mat₃ →L[ℝ] Gradient 3 Mat₃ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => Mat₃).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Mat₃) p)
  have hh := SobolevPath.sum Finset.univ fun p _ => (sobolev_matrix (h p)).linear (T p)
  refine hh.congr fun t _ => funext fun x => PiLp.ext fun q => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine ((Finset.sum_eq_single q (fun p _ hp => ?_) fun h => absurd (Finset.mem_univ q) h).trans
    ?_).symm
  · exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => Mat₃) hp.symm _
  · exact Pi.single_eq_same (M := fun _ : Fin 3 => Mat₃) q _

end Assembly

/-- The hypotheses of the proposition on `I = [0,a]`, a metric g, a symmetric two-tensor k and a
lapse n, jointly smooth with local smooth extensions through the faces, the equations (F2) and (F3),
the comparison `Λ⁻¹ e ≤ g ≤ Λ e`, `1 - n(t) ∈ L⁶` and the uniform bounds of `Dg`, k and `Dn` in
every `H^m`. -/
structure GlobalFlow (a Λ : ℝ) (g k : ℝ → BilinearField 𝓘(ℝ,X) X) (n : ℝ → X → ℝ) : Prop where
  pos : 0 < a
  one_le : 1 ≤ Λ
  metric : ∀ t ∈ Icc 0 a, IsRiemannian 𝓘(ℝ,X) (g t)
  symmetric : ∀ t ∈ Icc 0 a, ∀ x : X, ∀ v w, k t x v w = k t x w v
  smooth_metric : ChartSmooth (window 0 a) fun z => components (g z.1) z.2
  smooth_second : ChartSmooth (window 0 a) fun z => components (k z.1) z.2
  smooth_lapse : ChartSmooth (window 0 a) fun z => n z.1 z.2
  evolution : ∀ t ∈ Icc 0 a, ∀ x : X, ∀ v w,
    HasDerivWithinAt (fun s => g s x v w) (-2 * n t x * k t x v w) (Icc 0 a) t
  second : ∀ t, ∀ ht : t ∈ Icc 0 a, ∀ x : X, ∀ v w,
    HasDerivWithinAt (fun s => k s x v w)
      (-ClassicalLapse.hessian (metric t ht) (n t) x v w + n t x *
        ((metric t ht).ricciValue x v w - 2 * ClassicalLapse.square (g t) (k t) x v w)) (Icc 0 a) t
  trace : ∀ t, ∀ ht : t ∈ Icc 0 a, ∀ x, Initial.trace (metric t ht) (k t) x = 0
  lapse : ∀ t, ∀ ht : t ∈ Icc 0 a, ∀ x, Harmonic.laplacian (metric t ht) (n t) x =
    n t x * Initial.normSq (metric t ht) (k t) x
  range : ∀ t ∈ Icc 0 a, ∀ x, n t x ∈ Ioc 0 1
  comparable : ∀ t ∈ Icc 0 a, MetricWeights.Comparable (g t) Λ
  six : ∀ t ∈ Icc 0 a, MemLp (fun x => 1 - n t x) 6 volume
  sobolev : ∀ m, UniformSobolev (Icc 0 a) m (fun t => classicalGradient (components (g t))) ∧
    UniformSobolev (Icc 0 a) m (fun t => components (k t)) ∧
    UniformSobolev (Icc 0 a) m fun t => classicalGradient (n t)

namespace GlobalFlow

variable {a Λ : ℝ} {g k : ℝ → BilinearField 𝓘(ℝ,X) X} {n : ℝ → X → ℝ}

/-! ### Smoothness of the entries -/

theorem entry_metric (h : GlobalFlow a Λ g k n) (i j : Fin 3) :
    ChartSmooth (window 0 a) fun z => components (g z.1) z.2 i j :=
  (LowReference.smooth_iff h.pos).mpr
    ((coord i j).contDiff.comp_contDiffOn ((LowReference.smooth_iff h.pos).mp h.smooth_metric))

theorem entry_second (h : GlobalFlow a Λ g k n) (i j : Fin 3) :
    ChartSmooth (window 0 a) fun z => components (k z.1) z.2 i j :=
  (LowReference.smooth_iff h.pos).mpr
    ((coord i j).contDiff.comp_contDiffOn ((LowReference.smooth_iff h.pos).mp h.smooth_second))

theorem slice_metric (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ContDiff ℝ ∞ (components (g t)) := LowReference.slice_smooth h.smooth_metric ht

theorem slice_second (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ContDiff ℝ ∞ (components (k t)) := LowReference.slice_smooth h.smooth_second ht

theorem slice_lapse (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) :
    ContDiff ℝ ∞ (n t) := LowReference.slice_smooth h.smooth_lapse ht

/-- The spatial derivative of an entry is the entry of the derivative. -/
theorem partial_entry (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) (p i j : Fin 3)
    (x : X) : spacePartial p (fun z : ChartPoint => components (g z.1) z.2 i j) (t,x) =
      part p (components (g t)) x i j :=
  RicciCoordinates.part_coord ((h.slice_metric ht).differentiable (by simp) x) p i j

/-! ### The rates of the entries -/

/-- The rate `P = -2nk` of the metric. -/
theorem rate_metric (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) (i j : Fin 3) (x : X) :
    HasDerivWithinAt (fun s => components (g s) x i j) (-2 * n t x * components (k t) x i j)
      (Icc 0 a) t := h.evolution t ht x (axis i) (axis j)

/-- The rate `DP` of the first spatial derivatives of the metric. -/
theorem rate_partial (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) (p i j : Fin 3)
    (x : X) : timeDerivative 0 a (spacePartial p fun z : ChartPoint => components (g z.1) z.2 i j)
      (t,x) = part p (fun y => -2 * n t y * components (k t) y i j) x := by
  rw [LowReference.time_partial h.pos (h.entry_metric i j) ⟨ht, mem_univ x⟩]
  refine congrArg (fun f : X → ℝ => fderiv ℝ f x (axis p)) (funext fun y => ?_)
  exact (h.rate_metric ht i j y).derivWithin (uniqueDiffOn_Icc h.pos t ht)

/-- The rate `Q = -∇²n + n (Ric - 2k²)` of the second form. -/
theorem rate_second (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) (i j : Fin 3) (x : X) :
    HasDerivWithinAt (fun s => components (k s) x i j)
      (secondRate (components (g t)) (components (k t)) (n t) i j x) (Icc 0 a) t := by
  rw [← secondRate_eq (h.metric t ht) (h.slice_lapse ht)]
  exact h.second t ht x (axis i) (axis j)

/-! ### Uniform bounds -/

/-- The entries of g and `g⁻¹` are at most `Λ`. -/
theorem entry_bounds (h : GlobalFlow a Λ g k n) {t : ℝ} (ht : t ∈ Icc 0 a) (x : X) (i j : Fin 3) :
    ‖components (g t) x i j‖ ≤ Λ ∧ ‖(components (g t) x)⁻¹ i j‖ ≤ Λ := by
  have h₁ := (MetricWeights.matrix_bounds (h.metric t ht) h.one_le (h.comparable t ht) x).2.2
  rw [components_matrix] at h₁
  exact ⟨(Initial.ConnectionTrace.matrix_entry _ i j).trans h₁.1,
    (Initial.ConnectionTrace.matrix_entry _ i j).trans h₁.2⟩

/-- The coefficients `g⁻¹` and n are bounded in every `C_b^m`. The entries of `Dg`, k and `Dn` are
smooth and bounded in every `H^m`. -/
theorem uniform (h : GlobalFlow a Λ g k n) :
    (∀ i j m, UniformBounded (Icc 0 a) m fun t x => (components (g t) x)⁻¹ i j) ∧
    (∀ m, UniformBounded (Icc 0 a) m n) ∧
    (∀ p i j, (∀ t ∈ Icc 0 a, ContDiff ℝ ∞ fun x => part p (components (g t)) x i j) ∧
      ∀ m, UniformSobolev (Icc 0 a) m fun t x => part p (components (g t)) x i j) ∧
    (∀ i j, (∀ t ∈ Icc 0 a, ContDiff ℝ ∞ fun x => components (k t) x i j) ∧
      ∀ m, UniformSobolev (Icc 0 a) m fun t x => components (k t) x i j) ∧
    ∀ p, (∀ t ∈ Icc 0 a, ContDiff ℝ ∞ (part p (n t))) ∧
      ∀ m, UniformSobolev (Icc 0 a) m fun t => part p (n t) := by
  let T (p i j : Fin 3) : Gradient 3 Mat₃ →L[ℝ] ℝ :=
    (coord i j).comp (PiLp.proj 2 (fun _ : Fin 3 => Mat₃) p)
  have hD (p i j : Fin 3) : (∀ t ∈ Icc 0 a, ContDiff ℝ ∞ fun x => part p (components (g t)) x i j) ∧
      ∀ m, UniformSobolev (Icc 0 a) m fun t x => part p (components (g t)) x i j :=
    ⟨fun t ht => (coord i j).contDiff.comp
      (Elliptic.DifferenceQuotient.coord_smooth (h.slice_metric ht) p),
      fun m => (h.sobolev m).1.linear (T p i j)⟩
  have hK (i j : Fin 3) : (∀ t ∈ Icc 0 a, ContDiff ℝ ∞ fun x => components (k t) x i j) ∧
      ∀ m, UniformSobolev (Icc 0 a) m fun t x => components (k t) x i j :=
    ⟨fun t ht => (coord i j).contDiff.comp (h.slice_second ht),
      fun m => (h.sobolev m).2.1.linear (coord i j)⟩
  have hN (p : Fin 3) : (∀ t ∈ Icc 0 a, ContDiff ℝ ∞ (part p (n t))) ∧
      ∀ m, UniformSobolev (Icc 0 a) m fun t => part p (n t) :=
    ⟨fun t ht => Elliptic.DifferenceQuotient.coord_smooth (h.slice_lapse ht) p,
      fun m => (h.sobolev m).2.2.linear (PiLp.proj 2 (fun _ : Fin 3 => ℝ) p)⟩
  have F := uniform_factors (Icc 0 a)
  refine ⟨fun i j m => ?_, fun m => ?_, hD, hK, hN⟩
  · exact uniform_inverse (fun t ht => ⟨(components_two (h.metric t ht)).1, h.slice_metric ht⟩)
      ⟨Λ, fun t ht x i j => (h.entry_bounds ht x i j).2⟩
      (fun m p i j => F.bounded (hD p i j) m) m i j
  · have h₀ : ∃ C : ℝ, ∀ t ∈ Icc 0 a, ∀ x, ‖n t x‖ ≤ C := ⟨1, fun t ht x => by
      rw [Real.norm_of_nonneg (h.range t ht x).1.le]
      exact (h.range t ht x).2⟩
    cases m with
    | zero => exact .values (fun t ht => h.slice_lapse ht) h₀
    | succ m => exact .step (fun t ht => h.slice_lapse ht) h₀ fun p => F.bounded (hN p) m

/-- The paths of g, `Dg` and k at one order in time, entry by entry. -/
def Order (a : ℝ) (g k : ℝ → BilinearField 𝓘(ℝ,X) X) (r : ℕ∞) : Prop :=
  (∀ i j, BoundedPath 0 a r 0 fun t x => components (g t) x i j) ∧
  (∀ p i j m, SobolevPath 0 a r m fun t x => part p (components (g t)) x i j) ∧
  ∀ i j m, SobolevPath 0 a r m fun t x => components (k t) x i j

/-- The case `r = 0`. The rates are uniformly bounded, hence the paths are Lipschitz. -/
theorem order_zero (h : GlobalFlow a Λ g k n) : Order a g k 0 := by
  obtain ⟨hB, hn, hD, hK, hN⟩ := h.uniform
  have F := uniform_factors (Icc 0 a)
  have hP := F.metric_rate hn hK
  have hQ := F.second_rate hB hn hD hK hN
  have ht (t : ℝ) (ht : t ∈ Icc 0 a) := uniqueDiffOn_Icc h.pos t ht
  refine ⟨fun i j => ?_, fun p i j m => ?_, fun i j m => ?_⟩
  · exact bounded_zero h.pos
      (fun t ht => ((coord i j).contDiff.comp (h.slice_metric ht)).continuous)
      (fun x t ht => h.rate_metric ht i j x) ⟨Λ, fun t ht x => (h.entry_bounds ht x i j).1⟩
      (F.bounded (hP i j) 0).values_le
  · exact (sobolev_zero h.pos m (LowReference.smooth_partial h.pos (h.entry_metric i j) p)
      (fun m => ((hD p i j).2 m).congr fun t ht => funext fun x => h.partial_entry ht p i j x)
      fun m => ((F.deriv p (hP i j)).2 m).congr fun t ht => funext fun x =>
        h.rate_partial ht p i j x).congr
          fun t ht => funext fun x => (h.partial_entry ht p i j x).symm
  · exact sobolev_zero h.pos m (h.entry_second i j) (hK i j).2 fun m => ((hQ i j).2 m).congr
      fun t ht' => funext fun x => (h.rate_second ht' i j x).derivWithin (ht t ht')

/-- All paths at order r, by the lapse equation. -/
theorem paths (h : GlobalFlow a Λ g k n) {r : ℕ∞} (hr : Order a g k r) (m : ℕ) :
    BoundedPath 0 a r m (fun t => components (g t)) ∧
    BoundedPath 0 a r m (fun t x => (components (g t) x)⁻¹) ∧ BoundedPath 0 a r m n ∧
    SobolevPath 0 a r m (fun t => classicalGradient (components (g t))) ∧
    SobolevPath 0 a r m (fun t => components (k t)) ∧
    SobolevPath 0 a r m fun t => classicalGradient (n t) := by
  have hD (m : ℕ) : SobolevPath 0 a r m fun t => classicalGradient (components (g t)) :=
    sobolev_gradient fun p i j => hr.2.1 p i j m
  have hG (m : ℕ) : BoundedPath 0 a r m fun t => components (g t) :=
    bounded_of_gradient h.pos.le m (fun t ht => h.slice_metric ht) (bounded_matrix hr.1)
      (hD (m + 2))
  have hK (m : ℕ) : SobolevPath 0 a r m fun t => components (k t) :=
    sobolev_matrix fun i j => hr.2.2 i j m
  have hu : ∀ t ∈ Icc 0 a, ∃ u : Elliptic.WindowEnergy.Energy,
      ⇑u.value =ᵐ[volume] fun x => 1 - n t x := fun t ht => by
    obtain ⟨C, -, hC⟩ := (h.sobolev 0).2.2.lebesgue
    exact exists_energy (h.slice_lapse ht) (h.six t ht) (hC t ht).1
  choose! u hu using hu
  obtain ⟨-, h₁⟩ := recovery_step h.pos h.one_le h.metric (fun t ht => h.slice_second ht)
    (fun t ht => h.slice_lapse ht) h.comparable h.lapse hu hG hK
  exact ⟨hG m, (h₁ m).1, (h₁ m).2.1, hD m, hK m, (h₁ m).2.2⟩

/-- One more order in time, by the primitives of the rates. -/
theorem order_succ (h : GlobalFlow a Λ g k n) {r : ℕ} (hr : Order a g k r) :
    Order a g k (r + 1 : ℕ) := by
  have h₀ := h.order_zero
  obtain ⟨-, -, hD, hK, hN⟩ := h.uniform
  have F := path_factors 0 a r
  have hB (i j : Fin 3) (m : ℕ) : BoundedPath 0 a r m fun t x => (components (g t) x)⁻¹ i j :=
    (h.paths hr m).2.1.linear (coord i j)
  have hn (m : ℕ) : BoundedPath 0 a r m n := (h.paths hr m).2.2.1
  have hD' (p i j : Fin 3) := And.intro (hD p i j).1 (hr.2.1 p i j)
  have hK' (i j : Fin 3) := And.intro (hK i j).1 (hr.2.2 i j)
  have hN' (p : Fin 3) := And.intro (hN p).1 fun m =>
    (h.paths hr m).2.2.2.2.2.linear (PiLp.proj 2 (fun _ : Fin 3 => ℝ) p)
  have hP := F.metric_rate hn hK'
  have hQ := F.second_rate hB hn hD' hK' hN'
  refine ⟨fun i j => ?_, fun p i j m => ?_, fun i j m => ?_⟩
  · exact bounded_primitive h.pos (fun x t ht => h.rate_metric ht i j x) (h₀.1 i j)
      (F.bounded (hP i j) 0)
  · refine sobolev_primitive h.pos m (fun t ht => ((hD p i j).1 t ht).continuous)
      (fun t ht => ((F.deriv p (hP i j)).1 t ht).continuous) (fun x t ht => ?_)
      (h₀.2.1 p i j (m + 2)) ((F.deriv p (hP i j)).2 (m + 2))
    have h₁ := LowReference.time_derivative h.pos
      (LowReference.smooth_partial h.pos (h.entry_metric i j) p) ht x
    rw [h.rate_partial ht] at h₁
    exact h₁.congr (fun s hs => (h.partial_entry hs p i j x).symm) (h.partial_entry ht p i j x).symm
  · exact sobolev_primitive h.pos m (fun t ht => ((hK i j).1 t ht).continuous)
      (fun t ht => ((hQ i j).1 t ht).continuous) (fun x t ht => h.rate_second ht i j x)
      (h₀.2.2 i j (m + 2)) ((hQ i j).2 (m + 2))

/-- Proposition `st:classical-lapse:jets`. For all m and r in `ℕ₀`, the paths of `g, g⁻¹, n` belong
to `C^r(I; C_b^m)` and those of `Dg, k, Dn` belong to `C^r(I; H^m)`. -/
theorem jets (h : GlobalFlow a Λ g k n) (m r : ℕ) :
    BoundedPath 0 a r m (fun t => components (g t)) ∧
    BoundedPath 0 a r m (fun t x => (components (g t) x)⁻¹) ∧ BoundedPath 0 a r m n ∧
    SobolevPath 0 a r m (fun t => classicalGradient (components (g t))) ∧
    SobolevPath 0 a r m (fun t => components (k t)) ∧
    SobolevPath 0 a r m fun t => classicalGradient (n t) := by
  refine h.paths ?_ m
  induction r with
  | zero => exact h.order_zero
  | succ r ih => exact h.order_succ ih

end GlobalFlow

end Curvature.Recovery.LapseStep
