import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.WithDensity

/-!
# Measurable families of measures on a charted space

General measure theory for the section measures of `st:fm136-1:optical-slab`. A family of measures
which depends measurably on a parameter after testing against continuous functions with compact
support in the preferred charts is a measurable family, and it is an s-finite kernel. Therefore
Tonelli's theorem applies to all integrals over the family.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.PhaseSlab

section Kernels

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]

/-- A measurable family which is finite on the members of one countable partition is an s-finite
kernel. No uniformity in the parameter is needed. -/
theorem sfinite_of_partition (κ : Kernel Z X) {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (Function.onFun Disjoint B)) (hU : ⋃ n, B n = univ)
    (hf : ∀ z n, κ z (B n) < ⊤) : IsSFiniteKernel κ := by
  classical
  let S (n m : ℕ) : Set Z := {z | ⌊(κ z (B n)).toReal⌋₊ = m}
  have hS (n m) : MeasurableSet (S n m) :=
    (Nat.measurable_floor.comp (κ.measurable_coe (hB n)).ennreal_toReal)
      (measurableSet_singleton m)
  let η (n m : ℕ) : Kernel Z X := Kernel.piecewise (hS n m) (κ.restrict (hB n)) 0
  have hη (n m) : IsFiniteKernel (η n m) := by
    refine ⟨((m + 1 : ℕ) : ℝ≥0∞),ENNReal.natCast_lt_top _,fun z => ?_⟩
    rw [Kernel.piecewise_apply]
    split_ifs with hz
    · rw [Kernel.restrict_apply,Measure.restrict_apply_univ,← ENNReal.ofReal_toReal (hf z n).ne,
        ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (Nat.lt_floor_add_one (κ z (B n)).toReal).le
      rw [show ⌊(κ z (B n)).toReal⌋₊ = m from hz] at h
      exact_mod_cast h
    · simp
  have h1 (n) : κ.restrict (hB n) = Kernel.sum (η n) := by
    ext z A hA
    rw [Kernel.sum_apply,Measure.sum_apply _ hA,
      tsum_eq_single ⌊(κ z (B n)).toReal⌋₊ fun m hm => ?_]
    · rw [Kernel.piecewise_apply,if_pos (show z ∈ S n _ from rfl)]
    · rw [Kernel.piecewise_apply,if_neg (show z ∉ S n m from fun h => hm (Eq.symm h))]
      rfl
  have h2 : κ = Kernel.sum fun n => κ.restrict (hB n) := by
    ext1 z
    rw [Kernel.sum_apply]
    simp only [Kernel.restrict_apply]
    rw [← Measure.restrict_iUnion hd hB,hU,Measure.restrict_univ]
  have h3 (n) : IsSFiniteKernel (κ.restrict (hB n)) := by
    rw [h1]
    infer_instance
  rw [h2]
  infer_instance

end Kernels

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M]

/-- A nonnegative function of a chart, extended by zero. -/
def lift (χ : OpenPartialHomeomorph M E) (φ : E → ℝ) : M → ℝ≥0∞ :=
  χ.source.indicator fun x => ENNReal.ofReal (φ (χ x))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem lift_of_mem {χ : OpenPartialHomeomorph M E} {x : M} (hx : x ∈ χ.source) (φ : E → ℝ) :
    lift χ φ x = ENNReal.ofReal (φ (χ x)) := indicator_of_mem hx _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem lift_of_notMem {χ : OpenPartialHomeomorph M E} {x : M} (hx : x ∉ χ.source) (φ : E → ℝ) :
    lift χ φ x = 0 := indicator_of_notMem hx _

/-- The nonnegative continuous functions with compact support in a set. -/
structure Bump (W : Set E) (φ : E → ℝ) : Prop where
  continuous : Continuous φ
  nonneg : ∀ y, 0 ≤ φ y
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ W

/-- The part of M which a chart takes to K. -/
def piece (χ : OpenPartialHomeomorph M E) (K : Set E) : Set M := χ.source ∩ χ ⁻¹' K

variable [MeasurableSpace M] [BorelSpace M]

/-- A Borel piece of a map which is continuous on a Borel set. -/
theorem measurableSet_on {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {s : Set X} {t : Set Y}
    (hf : ContinuousOn f s) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  rw [← Subtype.image_preimage_coe]
  exact hs.subtype_image ((continuousOn_iff_continuous_restrict.mp hf).measurable ht)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurableSet_piece [MeasurableSpace E] [BorelSpace E] (χ : OpenPartialHomeomorph M E)
    {K : Set E} (hK : MeasurableSet K) : MeasurableSet (piece χ K) :=
  measurableSet_on χ.continuousOn χ.open_source.measurableSet hK

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_lift (χ : OpenPartialHomeomorph M E) {φ : E → ℝ} (hφ : Continuous φ) :
    Measurable (lift χ φ) := by
  classical
  have h : lift χ φ = χ.source.piecewise (fun x => ENNReal.ofReal (φ (χ x))) 0 :=
    (piecewise_eq_indicator).symm
  rw [h]
  exact ((ENNReal.continuous_ofReal.comp hφ).comp_continuousOn χ.continuousOn).measurable_piecewise
    continuousOn_const χ.open_source.measurableSet

variable {Z : Type*} [MeasurableSpace Z] {κ : Z → Measure M} {χ : OpenPartialHomeomorph M E}

section Compact

variable (hm : ∀ φ, Bump χ.target φ → Measurable fun z => ∫⁻ p, lift χ φ p ∂κ z)
    (hf : ∀ φ, Bump χ.target φ → ∀ z, ∫⁻ p, lift χ φ p ∂κ z < ⊤)
include hm hf

/-- The measure of a compact piece of a chart is finite and measurable in the parameter. -/
theorem compact_piece {K : Set E} (hK : IsCompact K) (hs : K ⊆ χ.target) :
    (Measurable fun z => κ z (piece χ K)) ∧ ∀ z, κ z (piece χ K) < ⊤ := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_cthickening_subset_open χ.open_target hs
  have hpos (n : ℕ) : 0 < δ / (n+1) := div_pos hδ n.cast_add_one_pos
  let φ (n : ℕ) (y : E) : ℝ := (thickenedIndicator (hpos n) K y : ℝ)
  have hle (n : ℕ) : δ / (n+1) ≤ δ := div_le_self hδ.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hb (n) : Bump χ.target (φ n) := by
    have hc : tsupport (φ n) ⊆ Metric.cthickening δ K := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_cthickening
      by_contra h
      refine hy ?_
      have h0 : y ∉ Metric.thickening (δ/(n+1)) K := fun h1 =>
        h (Metric.thickening_subset_cthickening_of_le (hle n) K h1)
      exact congrArg NNReal.toReal (thickenedIndicator_zero (hpos n) K h0)
    exact ⟨NNReal.continuous_coe.comp (thickenedIndicator (hpos n) K).continuous,
      fun y => NNReal.coe_nonneg _,
      HasCompactSupport.intro' hK.cthickening Metric.isClosed_cthickening fun y hy => by
        by_contra h
        exact hy (hc (subset_tsupport _ h)),
      hc.trans hsub⟩
  have hlift (n) (x : M) : lift χ (φ n) x ≤ lift χ (φ 0) x := by
    by_cases hx : x ∈ χ.source
    · rw [lift_of_mem hx,lift_of_mem hx]
      refine ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr ?_)
      refine thickenedIndicator_mono (hpos n) (hpos 0) ?_ K _
      exact div_le_div_of_nonneg_left hδ.le (by norm_num)
        (by simp)
    · rw [lift_of_notMem hx]
      exact zero_le
  have hlim (x : M) : Tendsto (fun n => lift χ (φ n) x) atTop
      (𝓝 ((piece χ K).indicator 1 x)) := by
    by_cases hx : x ∈ χ.source
    · simp only [lift_of_mem hx]
      have h0 : Tendsto (fun n : ℕ => δ / ((n:ℝ)+1)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ |>.congr
          fun n => by ring
      have h := tendsto_pi_nhds.mp
        (thickenedIndicator_tendsto_indicator_closure hpos h0 K) (χ x)
      rw [hK.isClosed.closure_eq] at h
      have h' := (ENNReal.continuous_coe.tendsto _).comp h
      have he : ((K.indicator (fun _ => (1:ℝ≥0)) (χ x) : ℝ≥0) : ℝ≥0∞) =
          (piece χ K).indicator 1 x := by
        by_cases hy : χ x ∈ K
        · rw [indicator_of_mem hy,indicator_of_mem (show x ∈ piece χ K from ⟨hx,hy⟩)]
          rfl
        · rw [indicator_of_notMem hy,indicator_of_notMem fun h : x ∈ piece χ K => hy h.2]
          rfl
      rw [he] at h'
      exact h'.congr fun n => (ENNReal.ofReal_coe_nnreal).symm
    · simp only [lift_of_notMem hx]
      rw [indicator_of_notMem fun h : x ∈ piece χ K => hx h.1]
      exact tendsto_const_nhds
  have hms := measurableSet_piece χ hK.measurableSet
  have hint (z) : Tendsto (fun n => ∫⁻ p, lift χ (φ n) p ∂κ z) atTop (𝓝 (κ z (piece χ K))) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := κ z) (lift χ (φ 0))
      (fun n => measurable_lift χ (hb n).continuous) (fun n => .of_forall (hlift n))
      (hf _ (hb 0) z).ne (.of_forall hlim)
    rwa [lintegral_indicator_one hms] at h
  refine ⟨measurable_of_tendsto_metrizable (fun n => hm _ (hb n)) (tendsto_pi_nhds.mpr hint),
    fun z => ?_⟩
  exact (le_of_tendsto' (hint z) fun n => lintegral_mono (hlift n)).trans_lt (hf _ (hb 0) z)

/-- All Borel subsets of a compact piece have measurable measure. -/
theorem borel_piece {K : Set E} (hK : IsCompact K) (hs : K ⊆ χ.target) {A : Set M}
    (hA : MeasurableSet A) (hAK : A ⊆ piece χ K) : Measurable fun z => κ z A := by
  classical
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let c : M → E := χ.source.piecewise χ fun _ => (0:E)
  have hc : Measurable c :=
    χ.continuousOn.measurable_piecewise continuousOn_const χ.open_source.measurableSet
  have hcx {x : M} (hx : x ∈ χ.source) : c x = χ x := piecewise_eq_of_mem _ _ _ hx
  let μ (z : Z) : Measure E := ((κ z).restrict (piece χ K)).map c
  have hμ (z) {F : Set E} (hF : MeasurableSet F) : μ z F = κ z (piece χ (K ∩ F)) := by
    rw [Measure.map_apply hc hF,Measure.restrict_apply (hc hF)]
    refine congrArg (κ z) (Set.ext fun x => ?_)
    refine ⟨fun h => ⟨h.2.1,h.2.2,?_⟩,fun h => ⟨?_,h.1,h.2.1⟩⟩
    · rw [← hcx h.2.1]
      exact h.1
    · rw [mem_preimage,hcx h.1]
      exact h.2.2
  have hfin (z) : IsFiniteMeasure (μ z) := by
    refine ⟨?_⟩
    rw [hμ z .univ,inter_univ]
    exact (compact_piece hm hf hK hs).2 z
  have hb : Measurable μ := by
    refine Measurable.measure_of_isPiSystem (borel_eq_generateFrom_isClosed (α := E))
      isPiSystem_isClosed (fun F hF => ?_) ?_
    · simp only [hμ _ (IsClosed.measurableSet hF)]
      exact (compact_piece hm hf (hK.inter_right hF) (inter_subset_left.trans hs)).1
    · simp only [hμ _ MeasurableSet.univ,inter_univ]
      exact (compact_piece hm hf hK hs).1
  have hA' : MeasurableSet (χ.target ∩ χ.symm ⁻¹' A) :=
    measurableSet_on χ.continuousOn_symm χ.open_target.measurableSet hA
  convert Measure.measurable_coe hA' |>.comp hb using 1
  funext z
  rw [Function.comp_apply,hμ z hA']
  refine congrArg (κ z) (Set.ext fun x => ⟨fun h => ?_,fun h => ?_⟩)
  · obtain ⟨h1,h2⟩ := hAK h
    exact ⟨h1,h2,χ.map_source h1,by rwa [mem_preimage,χ.left_inv h1]⟩
  · have h1 := h.2.2.2
    rwa [mem_preimage,χ.left_inv h.1] at h1

end Compact

/-- The criterion. It suffices to test with bumps in the preferred charts. -/
theorem measurable_family [ChartedSpace E M] [SecondCountableTopology M]
    (hm : ∀ (x : M) (φ : E → ℝ), Bump (chartAt E x).target φ →
      Measurable fun z => ∫⁻ p, lift (chartAt E x) φ p ∂κ z)
    (hf : ∀ (x : M) (φ : E → ℝ), Bump (chartAt E x).target φ →
      ∀ z, ∫⁻ p, lift (chartAt E x) φ p ∂κ z < ⊤) :
    Measurable κ ∧ ∃ B : ℕ → Set M, (∀ n, MeasurableSet (B n)) ∧
      Pairwise (Function.onFun Disjoint B) ∧ ⋃ n, B n = univ ∧ ∀ z n, κ z (B n) < ⊤ := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  cases isEmpty_or_nonempty M with
  | inl he =>
    refine ⟨Measure.measurable_of_measurable_coe _ fun A _ => ?_,fun _ => ∅,fun _ => .empty,
      fun _ _ _ => disjoint_empty _,Subsingleton.elim _ _,fun _ _ => by simp⟩
    rw [Set.eq_empty_of_isEmpty A]
    simp
  | inr hn =>
    have hball (x : M) : ∃ r > 0, Metric.closedBall (chartAt E x x) r ⊆ (chartAt E x).target :=
      Metric.nhds_basis_closedBall.mem_iff.mp
        ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
    choose r hr hsub using hball
    let K (x : M) : Set E := Metric.closedBall (chartAt E x x) (r x)
    have hK (x) : IsCompact (K x) := isCompact_closedBall _ _
    let C (x : M) : Set M := piece (chartAt E x) (K x)
    have hC (x) : C x ∈ 𝓝 x := inter_mem (chart_source_mem_nhds E x)
      ((chartAt E x).continuousAt (mem_chart_source E x) (Metric.closedBall_mem_nhds _ (hr x)))
    obtain ⟨s,hsc,hsU⟩ := TopologicalSpace.countable_cover_nhds hC
    have hne : s.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,biUnion_empty] at hsU
      exact (hsU.symm ▸ mem_univ hn.some : hn.some ∈ (∅ : Set M))
    obtain ⟨x,rfl⟩ := hsc.exists_eq_range hne
    rw [biUnion_range] at hsU
    have hCm (n) : MeasurableSet (C (x n)) := measurableSet_piece _ (hK _).measurableSet
    let B := disjointed fun n => C (x n)
    have hB (n) : MeasurableSet (B n) := MeasurableSet.disjointed hCm n
    have hBC (n) : B n ⊆ C (x n) := disjointed_subset _ n
    have hd : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
    have hU : ⋃ n, B n = univ := iUnion_disjointed.trans hsU
    refine ⟨Measure.measurable_of_measurable_coe _ fun A hA => ?_,B,hB,hd,hU,fun z n => ?_⟩
    · have he (z) : κ z A = ∑' n, κ z (A ∩ B n) := by
        rw [← measure_iUnion (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
          fun n => hA.inter (hB n),← inter_iUnion,hU,inter_univ]
      simp only [he]
      exact Measurable.tsum fun n => borel_piece (hm (x n)) (hf (x n)) (hK _) (hsub _)
        (hA.inter (hB n)) (inter_subset_right.trans (hBC n))
    · exact (measure_mono (hBC n)).trans_lt
        ((compact_piece (hm (x n)) (hf (x n)) (hK _) (hsub _)).2 z)

/-- The s-finite kernel of such a family. -/
theorem exists_kernel [ChartedSpace E M] [SecondCountableTopology M]
    (hm : ∀ (x : M) (φ : E → ℝ), Bump (chartAt E x).target φ →
      Measurable fun z => ∫⁻ p, lift (chartAt E x) φ p ∂κ z)
    (hf : ∀ (x : M) (φ : E → ℝ), Bump (chartAt E x).target φ →
      ∀ z, ∫⁻ p, lift (chartAt E x) φ p ∂κ z < ⊤) :
    ∃ K : Kernel Z M, IsSFiniteKernel K ∧ ∀ z, K z = κ z := by
  obtain ⟨h,B,hB,hd,hU,hB'⟩ := measurable_family hm hf
  exact ⟨⟨κ,h⟩,sfinite_of_partition _ hB hd hU hB',fun _ => rfl⟩

end Curvature.Optical.PhaseSlab
