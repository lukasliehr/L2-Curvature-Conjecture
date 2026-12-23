import Curvature.Coulomb.InitialFrame.Products
import Curvature.Coulomb.Initial.TemporalBound.Estimate
import Curvature.Coulomb.Initial.Weighted

/-!
# The size of the initial data of a normal chart

For Lemma `st:fd038-2:initial-chart`. The weak derivative arrays of the weighted lemma are the
classical ones for smooth arrays. The initial metric and second form of a vacuum normal chart are
smooth, satisfy the constraints and have the size `η ≤ 5 C_w d_in`, where
`d_in = ‖g(0) - I‖_{H²_{-1/2}} + ‖k(0)‖_{H¹_{-3/2}}`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open Connection.Temporal (VacuumChart)
open CoordinateDensity (matrix)
open Elliptic.ReferenceChart (D weighted)
open Harmonic (X)
open Initial (leafGram leafSecond startTime initialCost one_le_initialCost)
open Sobolev (axis classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "I" => 𝓘(ℝ, X)

/-! ### Classical derivative arrays -/

section Arrays

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {f : X → V}

omit [CompleteSpace V] in
theorem weakGradient_classical (hf : ContDiff ℝ ∞ f) :
    Sobolev.HasWeakGradient ⊤ f (classicalGradient f) :=
  ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _, fun _ =>
    Sobolev.hasWeakDeriv_of_contDiffOn (hf.of_le (by simp)).contDiffOn _⟩

omit [CompleteSpace V] in
theorem localSobolev_classical (hf : ContDiff ℝ ∞ f) (s : ℕ) : Weighted.LocalSobolev ⊤ s f :=
  Weighted.classical_localSobolev
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl s)).contDiffOn

theorem gradient_ae (hf : ContDiff ℝ ∞ f) :
    Weighted.gradient ⊤ f =ᵐ[volume] classicalGradient f := by
  have h := (localSobolev_classical hf 1).gradient_unique (weakGradient_classical hf)
  rwa [Weighted.vol_top] at h

/-- The first ordered array of a smooth function is the classical one. -/
theorem norm_first (hf : ContDiff ℝ ∞ f) (p : ℝ≥0∞) :
    eLpNorm (D 1 f) p volume = eLpNorm (classicalGradient f) p volume := by
  refine eLpNorm_congr_norm_ae ((gradient_ae hf).mono fun x hx => ?_)
  rw [← hx]
  exact (Weighted.gradient_eq_ordered ⊤ f x).symm

/-- The second ordered array of a smooth function is the classical one. -/
theorem norm_second (hf : ContDiff ℝ ∞ f) (p : ℝ≥0∞) : eLpNorm (D 2 f) p volume =
    eLpNorm (classicalGradient (classicalGradient f)) p volume := by
  have h₁ := (localSobolev_classical hf 2).weak_derivative_gradient
  have h₂ := weakGradient_classical (Canonical.gradient_smooth hf)
  have h₃ (i : Fin 3) : (fun x => Weighted.hessian ⊤ f x i) =ᵐ[volume]
      fun x => classicalGradient (classicalGradient f) x i := by
    have h := ((h₁.2 i).congr (ae_restrict_of_ae (gradient_ae hf))
      (.of_forall fun _ => rfl)).unique (h₂.2 i)
    rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  refine eLpNorm_congr_norm_ae ((ae_all_iff.mpr h₃).mono fun x hx => ?_)
  rw [← show Weighted.hessian ⊤ f x = classicalGradient (classicalGradient f) x from PiLp.ext hx]
  exact (Weighted.hessian_eq_ordered ⊤ f x).symm

end Arrays

/-! ### The initial data -/

/-- The metric `g(0)` of a normal chart. -/
def chartMetric (V : VacuumChart) : BilinearField I X := Leaf.metric V.space (startTime V)

/-- The second fundamental form `k(0)` of a normal chart. -/
def chartSecond (V : VacuumChart) : Field X ℝ 2 := Leaf.k V.space (startTime V)

/-- The size `d_in = ‖g(0) - I‖_{H²_{-1/2}} + ‖k(0)‖_{H¹_{-3/2}}`. -/
def chartSize (V : VacuumChart) : ℝ≥0∞ :=
  weighted 2 (-1/2) (fun x => leafGram V.space 0 x - 1) + weighted 1 (-3/2) (leafSecond V.space 0)

variable (V : VacuumChart)

theorem chart_riemannian : IsRiemannian I (chartMetric V) :=
  Leaf.riemannian V.space (startTime V)

theorem chart_matrix : matrix (chartMetric V) = leafGram V.space 0 :=
  funext fun x => Initial.leaf_matrix V.space (startTime V) x

theorem chart_deviation : deviation (chartMetric V) = fun x => leafGram V.space 0 x - 1 :=
  funext fun x => congrArg (· - 1) (congrFun (chart_matrix V) x)

theorem chart_components : components₂ (chartSecond V) = leafSecond V.space 0 := by
  funext x
  ext i j
  exact Initial.leaf_second V.space (startTime V) x (axis i) (axis j)

theorem chart_metric_smooth : ContDiff ℝ ∞ (leafGram V.space 0) :=
  chart_matrix V ▸ matrix_smooth (chart_riemannian V)

theorem chart_second_smooth : ContDiff ℝ ∞ (leafSecond V.space 0) :=
  chart_components V ▸ components₂_smooth (Leaf.k_smooth V.space (startTime V))

/-- The bounds of the weighted lemma for the classical derivatives. -/
theorem weighted_estimate (h : chartSize V < ⊤) :
    (⨆ x, ‖leafGram V.space 0 x - 1‖ₑ) +
        eLpNorm (classicalGradient (classicalGradient (leafGram V.space 0))) 2 volume +
        eLpNorm (classicalGradient (leafSecond V.space 0)) 2 volume +
        (⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalGradient (leafGram V.space 0)) p volume +
          eLpNorm (leafSecond V.space 0) p volume) ≤
      ENNReal.ofReal initialCost * chartSize V := by
  have hg := chart_metric_smooth V
  have hk := chart_second_smooth V
  have hh : ContDiff ℝ ∞ fun x => leafGram V.space 0 x - 1 := hg.sub contDiff_const
  have hd : classicalGradient (fun x => leafGram V.space 0 x - 1) =
      classicalGradient (leafGram V.space 0) := by
    rw [← chart_deviation, Canonical.deviation_gradient, chart_matrix]
  have h₁ := Initial.initial_bounds hh hk h
  rw [norm_second hh, norm_first hk, hd] at h₁
  simpa only [chartSize, norm_first hh, hd] using h₁

/-- The size `η` of the initial data. -/
theorem chart_eta (h : chartSize V < ⊤) : eta (chartMetric V) (chartSecond V) ≤
    ENNReal.ofReal (5 * initialCost) * chartSize V := by
  have h₁ := weighted_estimate V h
  set a : ℝ≥0∞ := ⨆ x, ‖leafGram V.space 0 x - 1‖ₑ
  set b := eLpNorm (classicalGradient (classicalGradient (leafGram V.space 0))) 2 volume
  set c := eLpNorm (classicalGradient (leafSecond V.space 0)) 2 volume
  set s : ℝ≥0∞ := ⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalGradient (leafGram V.space 0)) p volume +
          eLpNorm (leafSecond V.space 0) p volume
  have h₂ : eLpNorm (classicalGradient (leafGram V.space 0)) 2 volume +
      eLpNorm (leafSecond V.space 0) 2 volume ≤ s :=
    le_iSup₂_of_le (2:ℝ≥0∞) ⟨le_rfl, by norm_num⟩ le_rfl
  have h₃ : eLpNorm (fun x => leafGram V.space 0 x - 1) ⊤ volume ≤ a := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x =>
      le_iSup (fun x => ‖leafGram V.space 0 x - 1‖ₑ) x)
  have he : eta (chartMetric V) (chartSecond V) =
      eLpNorm (fun x => leafGram V.space 0 x - 1) ⊤ volume +
        eLpNorm (classicalGradient (leafGram V.space 0)) 2 volume + b +
          (eLpNorm (leafSecond V.space 0) 2 volume + c) := by
    rw [eta, normOne, Canonical.order_one, Canonical.order_one,
      Canonical.order_two (deviation_smooth (chart_riemannian V)), Canonical.deviation_gradient,
      chart_matrix, chart_deviation, chart_components]
  have h₄ : a + b + c + s ≤ ENNReal.ofReal initialCost * chartSize V := h₁
  have h₅ : eta (chartMetric V) (chartSecond V) ≤ a + b + c + s := by
    rw [he]
    refine (add_le_add (add_le_add (add_le_add h₃ le_rfl) le_rfl) le_rfl).trans ?_
    calc _ = a + b + c + (eLpNorm (classicalGradient (leafGram V.space 0)) 2 volume +
          eLpNorm (leafSecond V.space 0) 2 volume) := by ring
      _ ≤ _ := add_le_add le_rfl h₂
  refine (h₅.trans h₄).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  linarith [one_le_initialCost]

/-- The initial data satisfy the constraints and form a coordinate datum. -/
theorem chart_datum (h : chartSize V < ⊤) : Datum (chartMetric V) (chartSecond V) := by
  refine datum_of_eta (chart_riemannian V) (Leaf.k_smooth V.space (startTime V)) (fun x u v => ?_)
    (Initial.leaf_trace V (startTime V)) (Initial.leaf_divergence V (startTime V))
      ((chart_eta V h).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h))
  exact (Initial.leaf_second V.space (startTime V) x u v).trans
    (((Initial.chart_equations V (startTime V).property x).symmetric u v).trans
      (Initial.leaf_second V.space (startTime V) x v u).symm)

end Curvature.Coulomb.InitialFrame
