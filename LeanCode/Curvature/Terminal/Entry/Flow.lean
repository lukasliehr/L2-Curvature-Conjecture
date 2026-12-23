import Curvature.ClassicalLapse.Continuation
import Curvature.ClassicalLapse.Continuation.Comparison
import Curvature.ClassicalLapse.InitialCharts
import Curvature.Coulomb.Exhaustion
import Curvature.Hilbert.NFLapse.Energy
import Curvature.LowReference.CrossingCoefficients
import Curvature.Recovery.LapseStep.Jets
import Curvature.Restart.Assemble.Size
import Curvature.Terminal.Budget
import Curvature.Terminal.Entry.Exterior
import Curvature.Terminal.Entry.Uniform

/-!
# The classical flow in the initial coordinates

For Lemma `st:a20-reference-buffer:coefficients`. The labels are Cartesian. The metric, the second
form and the lapse of a development with a uniform bound of the second form and of every intrinsic
size on `[0,b)` satisfy the hypotheses of the lapse estimates on `[0,a]` for every `a < b`. The
fields are jointly smooth, hence bounded with all derivatives on compact sets. The normal chart
estimates bound them near infinity.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal.Entry

open ClassicalLapse (tensorSize)
open Harmonic (X volumeMeasure)
open LowReference (window)
open MetricWeights (Comparable)
open Recovery.LapseStep (GlobalFlow UniformSobolev)
open Restart.GraphSlab (lengthSup)
open Sobolev (classicalGradient)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

universe u

theorem volume_congr {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold S₃ ∞ Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {g g' : BilinearField S₃ Y}
    (hg : IsRiemannian S₃ g) (hg' : IsRiemannian S₃ g') (he : g = g') :
    volumeMeasure hg = volumeMeasure hg' := by
  subst he
  rfl

section Labels

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F) {a b κ : ℝ} {A : ℕ → ℝ}

/-- The bounds of the leaves are bounds of the pulled back forms on the labels. -/
theorem label_bounds (hk : ∀ s : J, s.val < b → lengthSup (d.datum s) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.datum s).P j ≤ ENNReal.ofReal (A j)) :
    (∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ) ∧
    ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j) :=
  ⟨fun s hs => (Restart.label_norm d s).trans_le (hk s hs),
    fun s hs j => (Restart.label_size d s j).trans_le (hp s hs j)⟩

/-- The deviation of the lapse from one is in `L⁶` of the leaf, and the lapse tends to one at
infinity. -/
theorem label_lapse (H : ClassicalLapse.EndData D) (hd : d.Smooth) (hJ : Ico 0 b ⊆ J.carrier)
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → lengthSup (d.datum s) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.datum s).P j ≤ ENNReal.ofReal (A j))
    (ha : 0 < a) (hab : a < b) (s : J) (hs : s.val ≤ a) :
    eLpNorm (fun x => 1 - d.labelLapse s.val x) 6
        (volumeMeasure (d.product.riemannian d.space s)) < ⊤ ∧
      Tendsto (d.labelLapse s.val) (cocompact D.M) (𝓝 1) := by
  obtain ⟨C⟩ := H.initial_charts
  letI := H.noncompact
  obtain ⟨hk',hp'⟩ := label_bounds d hk hp
  obtain ⟨U,hg,-,hn,-⟩ := d.prefix_family hd C (ha.trans hab) hJ hκ hA hk' hp' ha hab
  have ht : s.val ∈ Icc 0 a := ⟨J.nonneg s.property,hs⟩
  have h₁ : eLpNorm (U.u s.val) 6 (volumeMeasure (U.metric s.val ht)) < ⊤ :=
    (U.u_six s.val ht).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (U.k_two_finite s.val ht 0))
  have h₂ := U.tendsto_n s.val ht
  rw [volume_congr (U.metric s.val ht) (d.product.riemannian d.space s) (congrFun hg s.val)] at h₁
  have hu : U.u s.val = fun x => 1 - d.labelLapse s.val x := by
    funext x
    change 1 - U.n s.val x = _
    rw [hn]
  rw [hu] at h₁
  rw [hn] at h₂
  exact ⟨h₁,h₂⟩

/-- In global coordinates in which the leaf metric is comparable with the Euclidean metric, the
deviation of the lapse is in `L⁶` for the Euclidean volume. -/
theorem label_six (H : ClassicalLapse.EndData D) (hd : d.Smooth) (hJ : Ico 0 b ⊆ J.carrier)
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → lengthSup (d.datum s) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.datum s).P j ≤ ENNReal.ofReal (A j))
    (ha : 0 < a) (hab : a < b) (s : J) (hs : s.val ≤ a) (x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hc : Comparable (inducedField S₃ S₃ x.symm (d.product.metric s.val)) Λ) :
    eLpNorm (fun z => 1 - d.labelLapse s.val (x.symm z)) 6 volume < ⊤ :=
  (CoordinateDensity.eLpNorm_comp_le (d.product.riemannian d.space s) x.symm
    (EuclideanSpace.basisFun (Fin 3) ℝ) hΛ hc (fun p => 1 - d.labelLapse s.val p) 6).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (label_lapse d H hd hJ hκ hA hk hp ha hab s hs).1)

end Labels

section Cartesian

variable {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {S : SpaceData g₀ k₀} {Λ₀ : ℝ}
    {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {I : ModelWithCorners ℝ E K}
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : X → M} {F : ℝ × X → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development S.datum I J h t ι F)

/-- The Cartesian arrays of the leaf fields are jointly smooth. -/
theorem joint_arrays (hd : d.Smooth) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => components (d.product.metric z.1) z.2) (J.carrier ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => components (d.product.second d.space z.1) z.2)
      (J.carrier ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => d.labelLapse z.1 z.2) (J.carrier ×ˢ univ) := by
  have hj := d.labelJoint hd (OpenPartialHomeomorph.refl X) Budget.chart_mem
  refine ⟨Coulomb.matrix_smoothOn fun i j => ?_,Coulomb.matrix_smoothOn fun i j => ?_,
    (hj 0 0).2.2⟩
  · have h₁ := (hj i j).1
    simp only [Budget.matrix_refl] at h₁
    exact h₁
  · have h₁ := (hj i j).2.1
    simp only [Budget.matrix_refl] at h₁
    exact h₁

variable (hb₀ : CartesianBounds g₀ k₀ Λ₀) (hd : d.Smooth) {a b κ : ℝ} {A : ℕ → ℝ}
    (hJ : Ico 0 b ⊆ J.carrier) (hκ : 0 ≤ κ)
    (hk : ∀ s : J, s.val < b → lengthSup (d.datum s) ≤ ENNReal.ofReal κ)

include hb₀ hd hJ hκ hk

/-- The leaf metrics are comparable with the Euclidean metric with a constant which only depends on
`Λ₀`, b and the bound of the second form. -/
theorem flow_comparable (hb : 0 < b) {s : ℝ} (hs : s ∈ Ico 0 b) :
    Comparable (d.product.metric s) (Λ₀ * Real.exp (2*b*κ)) := by
  intro x v
  have h₁ := d.label_metric_comparison hd (S.initialCoordinates hb₀).endData hb hJ hκ
    (fun s hs => (Restart.label_norm d s).trans_le (hk s hs)) hs.1 hs.2 x v
  have h₂ := hb₀.comparable x v
  have he := Real.exp_pos (2*b*κ)
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₂.1 (Real.exp_pos _).le).trans h₁.1)
    rw [Real.exp_neg,mul_inv]
    ring
  · refine (h₁.2.trans (mul_le_mul_of_nonneg_left h₂.2 he.le)).trans (le_of_eq ?_)
    ring

variable (hA : ∀ j, 0 ≤ A j)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.datum s).P j ≤ ENNReal.ofReal (A j))
    (ha : 0 < a) (hab : a < b)

include hA hp ha hab

/-- The deviation of the lapse from one is in `L⁶` for the Euclidean volume. -/
theorem flow_six {s : ℝ} (hs : s ∈ Icc 0 a) : MemLp (fun x => 1 - d.labelLapse s x) 6 volume := by
  have hb := ha.trans hab
  have hs' : s ∈ Ico 0 b := ⟨hs.1,hs.2.trans_lt hab⟩
  have hi := hJ hs'
  have h₃ := (joint_arrays d hd).2.2
  have h₅ : ContDiff ℝ ∞ (d.labelLapse s) := contDiffOn_univ.mp
    (h₃.comp (contDiffOn_const.prodMk contDiffOn_id) fun x _ => ⟨hi,mem_univ x⟩)
  have hΛ : 1 ≤ Λ₀ * Real.exp (2*b*κ) := one_le_mul_of_one_le_of_one_le hb₀.one_le
    (Real.one_le_exp (by positivity))
  refine ⟨(continuous_const.sub h₅.continuous).aestronglyMeasurable,?_⟩
  refine label_six d (S.initialCoordinates hb₀).endData hd hJ hκ hA hk hp ha hab ⟨s,hi⟩ hs.2
    (Diffeomorph.refl S₃ X ∞) hΛ ?_
  exact (LowReference.induced_refl (d.product.metric s)).symm ▸
    flow_comparable d hb₀ hd hJ hκ hk hb hs'

/-- The uniform bounds in every `H^m`. -/
theorem flow_sobolev (m : ℕ) :
    UniformSobolev (Icc 0 a) m (fun s => classicalGradient (components (d.product.metric s))) ∧
    UniformSobolev (Icc 0 a) m (fun s => components (d.product.second d.space s)) ∧
    UniformSobolev (Icc 0 a) m fun s => classicalGradient (d.labelLapse s) := by
  obtain ⟨C⟩ := (S.initialCoordinates hb₀).endData.initial_charts
  have hs : Icc 0 a ×ˢ (univ : Set X) ⊆ J.carrier ×ˢ univ :=
    prod_mono (fun s hs => hJ ⟨hs.1,hs.2.trans_lt hab⟩) Subset.rfl
  obtain ⟨h₁,h₂,h₃⟩ := joint_arrays d hd
  replace h₁ := h₁.mono hs
  replace h₂ := h₂.mono hs
  replace h₃ := h₃.mono hs
  obtain ⟨hk',hp'⟩ := label_bounds d hk hp
  have hc (s : ℝ) (hs : s ∈ Icc 0 a) := (d.normal_chart hd C (ha.trans hab) hJ le_rfl hκ hA hk' hp'
    ⟨hs.1,hs.2.trans_lt hab⟩).1
  have hj {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → X → V)
      (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (Icc 0 a ×ˢ univ)) (s : ℝ)
      (hs : s ∈ Icc 0 a) : ContDiff ℝ ∞ (f s) := contDiffOn_univ.mp
    (hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun x _ => ⟨hs,mem_univ x⟩)
  have h₄ := gradient_joint (f := fun s => components (d.product.metric s)) ha h₁
  have h₆ := hj (fun s => components (d.product.metric s)) h₁
  have h₇ := hj (fun s => components (d.product.second d.space s)) h₂
  have h₅ := gradient_joint (f := d.labelLapse) ha h₃
  exact ⟨uniformSobolev_of_exterior (ρ := 2) ha h₄ fun α =>
      ⟨_,fun s hs => exterior_first C (hc s hs) (h₆ s hs) α⟩,
    uniformSobolev_of_exterior (ρ := 2) ha h₂ fun α =>
      ⟨_,fun s hs => exterior_second C (hc s hs) (h₇ s hs) α⟩,
    uniformSobolev_of_exterior (ρ := 2) ha h₅ fun α =>
      ⟨_,fun s hs => exterior_lapse C (hc s hs) (hj d.labelLapse h₃ s hs) α⟩⟩

/-- **The flow on `[0,a]`.** The leaf fields in the Cartesian labels satisfy all hypotheses of the
lapse estimates, with the comparison constant `Λ₀ e^{2bκ}`. -/
theorem flow : GlobalFlow a (Λ₀ * Real.exp (2*b*κ)) d.product.metric (d.product.second d.space)
    d.labelLapse := by
  have hb := ha.trans hab
  have hs (s : ℝ) (hs : s ∈ Icc 0 a) : s ∈ Ico 0 b := ⟨hs.1,hs.2.trans_lt hab⟩
  have hi : Icc 0 a ⊆ J.carrier := fun s h => hJ (hs s h)
  have hw : window 0 a ⊆ J.carrier ×ˢ univ := prod_mono hi Subset.rfl
  have hΛ : 1 ≤ Λ₀ * Real.exp (2*b*κ) := one_le_mul_of_one_le_of_one_le hb₀.one_le
    (Real.one_le_exp (by positivity))
  letI := (S.initialCoordinates hb₀).endData.noncompact
  obtain ⟨h₁,h₂,h₃⟩ := joint_arrays d hd
  exact {
    pos := ha
    one_le := hΛ
    metric := fun s h => d.product.riemannian d.space ⟨s,hi h⟩
    symmetric := fun s h => (d.labelledDatum ⟨s,hi h⟩).symmetric
    smooth_metric := (LowReference.smooth_iff ha).mpr (h₁.mono hw)
    smooth_second := (LowReference.smooth_iff ha).mpr (h₂.mono hw)
    smooth_lapse := (LowReference.smooth_iff ha).mpr (h₃.mono hw)
    evolution := fun s h x v w => (d.labelEvol hd ⟨s,hi h⟩ x v w).mono hi
    second := fun s h x v w => (d.labelSecond ⟨s,hi h⟩ x v w).mono hi
    trace := fun s h x => (d.labelConstraints ⟨s,hi h⟩ x).1
    lapse := fun s h x => d.maximal_lapse ⟨s,hi h⟩ x
    range := fun s h x => d.labelRange hd ⟨s,hi h⟩ x
    comparable := fun s h => flow_comparable d hb₀ hd hJ hκ hk hb (hs s h)
    six := fun s h => flow_six d hb₀ hd hJ hκ hk hA hp ha hab h
    sobolev := flow_sobolev d hb₀ hd hJ hκ hk hA hp ha hab }

end Cartesian

end Curvature.Terminal.Entry
