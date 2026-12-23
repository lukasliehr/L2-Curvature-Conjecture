import Curvature.Connection.Temporal.Classes
import Curvature.Coulomb.Window.DensityPaths
import Curvature.Coulomb.Window.Paths
import Curvature.Elliptic.ReferenceChart.Comparison
import Curvature.Sobolev.Three

/-!
# Norms and paths for the temporal connection

Remark `st:connection:temporal-norms:background`. The first section fixes the norms: Lebesgue
classes, square sums over finite arrays, the square sum of weak derivatives for `Hᵐ`, continuous
paths and finite intersections of Lebesgue spaces. Item 1 is the Sobolev inequality with its
density statement, item 2 the embedding `H² → C⁰ ∩ L^∞` with four times the Fourier constant, and
item 3 consists of `holder_operation` and `finite_comparison`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal

open Weighted (X JetIndex unweightedNorm)
open Coulomb.Window (LpPath lpPath_iff SobolevPath)
open Elliptic.ReferenceChart (Mem Space squareMap squareMap_norm multiCost)
open Connection.Buffer (H)
open Sobolev (HasWeakGradient Gradient classicalGradient embeddingConstant Hs)

section Norms

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- The norm at a finite exponent. A restricted norm is the case of a restricted measure. -/
theorem norm_finite {p : ℝ} (hp : 1 ≤ p) {u : α → E} (hu : MemLp u (ENNReal.ofReal p) μ) :
    ‖hu.toLp u‖ = (∫ x, ‖u x‖ ^ p ∂μ) ^ (1 / p) :=
  (Lp.norm_toLp _ _).trans (FiniteBochner.norm_formula hp hu)

/-- The norm at the infinite exponent is the essential supremum. -/
theorem norm_essential {u : α → E} (hu : MemLp u ⊤ μ) :
    ‖hu.toLp u‖ = (essSup (fun x => ‖u x‖ₑ) μ).toReal := by
  rw [Lp.norm_toLp,eLpNorm_exponent_top,eLpNormEssSup]

/-- The length of a finite array is the square sum of the lengths of its entries. -/
theorem array_norm {ι : Type*} [Fintype ι] (W : PiLp 2 fun _ : ι => E) :
    ‖W‖ = √(∑ i, ‖W i‖ ^ 2) := PiLp.norm_eq_of_L2 W

/-- The norm of `Hᵐ`: the square sum over multi-indices of the norms of the weak derivatives. -/
theorem sobolev_norm [NormedSpace ℝ E] (m : ℕ) (u : X → E) :
    unweightedNorm ⊤ m u =
      (∑ β : JetIndex m, eLpNorm (Weighted.derivative ⊤ β.val u) 2 volume ^ 2) ^ (1 / 2 : ℝ) := by
  rw [unweightedNorm,Weighted.unweightedSq,Weighted.vol_top]

/-- The sum of the norms of a common class in finitely many Lebesgue spaces. -/
def interNorm (S : Finset ℝ≥0∞) (μ : Measure α) (u : α → E) : ℝ≥0∞ := ∑ p ∈ S, eLpNorm u p μ

/-- A path of Borel fields that is continuous into the intersection of finitely many Lebesgue
spaces with the sum norm. -/
structure InterPath [MeasurableSpace E] (I : Set ℝ) (S : Finset ℝ≥0∞) (μ : Measure α)
    (V : ℝ → α → E) : Prop where
  borel : ∀ t ∈ I, Measurable (V t)
  finite : ∀ t ∈ I, interNorm S μ (V t) < ⊤
  continuous : ∀ t ∈ I, Tendsto (fun s => interNorm S μ (V s - V t)) (𝓝[I] t) (𝓝 0)

/-- Continuity into a finite intersection is continuity into each of the spaces. -/
theorem interPath_iff [MeasurableSpace E] {I : Set ℝ} {S : Finset ℝ≥0∞} (hS : S.Nonempty)
    {V : ℝ → α → E} : InterPath I S μ V ↔ ∀ p ∈ S, LpPath I p μ V := by
  constructor
  · intro h p hp
    have hl (u : α → E) : eLpNorm u p μ ≤ interNorm S μ u :=
      Finset.single_le_sum (f := fun p => eLpNorm u p μ) (fun _ _ => zero_le) hp
    exact ⟨h.borel,fun t ht => (hl _).trans_lt (h.finite t ht),fun t ht =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.continuous t ht)
        (fun _ => zero_le) fun s => hl _⟩
  · intro h
    obtain ⟨p,hp⟩ := hS
    refine ⟨(h p hp).borel,fun t ht => ENNReal.sum_lt_top.mpr fun q hq => (h q hq).finite t ht,
      fun t ht => ?_⟩
    have hs := tendsto_finsetSum S fun q hq => (h q hq).continuous t ht
    simpa only [Finset.sum_const_zero] using! hs

end Norms

section Paths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} {m : ℕ} {V : ℝ → X → E}

theorem path_zero_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hab : a ≤ b)
    {y : ℝ → Y} : Buffer.Path a b 0 y ↔ ContinuousOn y (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [Icc_self]
    exact ⟨fun _ => continuousOn_singleton _ _,fun _ => Buffer.path_singleton _ _ _⟩
  · rw [Buffer.Path,if_neg hab.ne]
    exact contDiffOn_zero

/-- A path of classes in `Hᵐ`, continuous in the square sum norm of the weak derivatives. -/
structure HPath (I : Set ℝ) (m : ℕ) (V : ℝ → X → E) : Prop where
  mem : ∀ t ∈ I, Mem m (V t)
  continuous : ∀ t ∈ I, Tendsto (fun s => unweightedNorm ⊤ m (V s - V t)) (𝓝[I] t) (𝓝 0)

theorem value_sub {u v : Space m E} {f g : X → E} (hu : ⇑(H.value m u) =ᵐ[volume] f)
    (hv : ⇑(H.value m v) =ᵐ[volume] g) : ⇑(H.value m (u - v)) =ᵐ[volume] f - g := by
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (hu.sub hv)

/-- These are the paths of order zero in the Sobolev spaces of the project. -/
theorem hPath_iff (hab : a ≤ b) : HPath (Icc a b) m V ↔ SobolevPath a b 0 m V := by
  classical
  constructor
  · intro h
    choose! F hF using fun t (ht : t ∈ Icc a b) => (h.mem t ht).exists_class
    refine ⟨F,(path_zero_iff hab).mpr fun t ht => ?_,hF⟩
    rw [ContinuousWithinAt,tendsto_iff_edist_tendsto_0]
    have hc := ENNReal.Tendsto.const_mul (h.continuous t ht)
      (Or.inr (ENNReal.ofReal_ne_top (r := multiCost m)))
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [squareMap_norm (value_sub (hF s hs) (hF t ht)),edist_eq_enorm_sub,← ofReal_norm,
      ← ofReal_norm,← ENNReal.ofReal_mul (Elliptic.ReferenceChart.multiCost_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Elliptic.ReferenceChart.square_bounds (F s - F t)).2
  · rintro ⟨F,hc,hF⟩
    rw [path_zero_iff hab] at hc
    refine ⟨fun t ht => Elliptic.ReferenceChart.mem_iff_class.mpr ⟨F t,hF t ht⟩,fun t ht => ?_⟩
    have hd := tendsto_iff_edist_tendsto_0.mp (hc t ht)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [squareMap_norm (value_sub (hF s hs) (hF t ht)),edist_eq_enorm_sub,← ofReal_norm,
      ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Elliptic.ReferenceChart.square_bounds (F s - F t)).1

end Paths

/-- Item 1. The Sobolev inequality for real functions with the constant `4/√3`, and the density of
real compactly supported smooth functions in both norms. -/
theorem sobolev_six {v : X → ℝ} {G : X → Gradient 3 ℝ} (h : HasWeakGradient ⊤ v G)
    (hv : MemLp v 6 volume) (hG : MemLp G 2 volume) :
    eLpNorm v 6 volume ≤ ENNReal.ofReal (4 / √3) * eLpNorm G 2 volume ∧
    ∃ w : ℕ → X → ℝ, (∀ j, HasCompactSupport (w j)) ∧ (∀ j, ContDiff ℝ ∞ (w j)) ∧
      Tendsto (fun j => eLpNorm (w j - v) 6 volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (classicalGradient (w j) - G) 2 volume) atTop (𝓝 0) := by
  refine ⟨(Sobolev.sobolev_three h hG (.inl hv)).2,?_⟩
  obtain ⟨w,hc,hs,ht⟩ := Sobolev.sobolev_three_approximation h hG (.inl hv)
  exact ⟨w,hc,hs,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun _ => le_self_add,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun _ => le_add_self⟩

/-- The constant `4 c_{3,2}` of item 2. -/
def supBound : ℝ := 4 * (embeddingConstant 3 2).toReal

theorem supBound_nonneg : 0 ≤ supBound := mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem two_threshold : ((3 : ℕ) : ℝ) / 2 < ((2 : ℕ) : ℝ) := by norm_num

/-- Item 2 for a finite-dimensional real inner product space. A class in `H²` has a continuous
representative bounded by `4 c_{3,2}` times the norm of the weak derivatives. -/
theorem h2_representative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : X → E} (hv : Mem 2 v) :
    ∃ w : X → E, Continuous w ∧ w =ᵐ[volume] v ∧
      ∀ x, ‖w x‖ ≤ supBound * (unweightedNorm ⊤ 2 v).toReal := by
  obtain ⟨u,hu⟩ := hv.exists_class
  refine ⟨Hs.realRepresentative (H.fourier 2 u),
    Hs.realRepresentative_continuous two_threshold _,?_,fun x => ?_⟩
  · refine EventuallyEq.trans ?_ hu
    rw [← H.physical]
    exact Hs.realRepresentative_ae two_threshold _ _
  have h₁ := Hs.realRepresentative_bound two_threshold (H.fourier 2 u) x
  have h₂ := (Hs.real_integer_norm_bounds (u := H.fourier 2 u)
    (g := fun β => Einstein.Iteration.Graph.part 2 β (H.fourier 2 u))
    (fun _ ha => Einstein.Iteration.Graph.weak ha _)).2
  have h₃ : ‖H.fourier 2 u‖ ≤ 4 * ‖squareMap 2 E u‖ := by
    refine le_of_sq_le_sq (h₂.trans_eq ?_) (by positivity)
    rw [← Finset.sum_coe_sort (Sobolev.indices 3 2),mul_pow,
      show ‖squareMap 2 E u‖ ^ 2 = ∑ β, ‖H.read β u‖ ^ 2 from PiLp.norm_sq_eq_of_L2 _ _]
    congr 1
    · norm_num
    · exact Finset.sum_congr rfl fun β _ => by rw [← H.formula]
  rw [squareMap_norm hu,toReal_enorm]
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₃ ENNReal.toReal_nonneg).trans_eq ?_)
  rw [supBound]
  ring_nf

/-- Item 2 for a finite-dimensional complex inner product space, with its real structure. -/
theorem h2_representative_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {v : X → E} :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    Mem 2 v → ∃ w : X → E, Continuous w ∧ w =ᵐ[volume] v ∧
      ∀ x, ‖w x‖ ≤ supBound * (unweightedNorm ⊤ 2 v).toReal := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  haveI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact h2_representative

end Curvature.Connection.Temporal
