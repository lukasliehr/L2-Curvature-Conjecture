import Curvature.Geometry.MetricDefinitions.ParallelODE
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Parallel sections in a finite-rank bundle

Lemma 75.7 (`st:fm109-2:frames`), second assertion. The columns of the
connection operator are the covariant derivatives of the chosen frame
applied to the actual curve velocity. They are smooth by the smoothness
of the connection on local sections. The linear equation is solved in
the model fibre and the solution is pulled back into the bundle.
-/

open Filter Module Set Bundle FiberBundle
open scoped ContDiff Bundle Manifold Topology

noncomputable section

namespace Curvature.Parallel

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {ι : Type*} [Fintype ι]

def velocity (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (J : Set ℝ) (t : ℝ) :
    TangentSpace I (γ t) := mfderivWithin 𝓘(ℝ) I γ J t (1 : ℝ)

variable (D : CovariantDerivative I F V)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (b : Basis ι ℝ F)

def column (γ : ℝ → M) (J : Set ℝ) (i : ι) (t : ℝ) : F :=
  e.continuousLinearMapAt ℝ (γ t) (D (e.localFrame b i) (γ t) (velocity I γ J t))

variable [FiniteDimensional ℝ F]

/-- Matrix of the connection evaluated on the velocity, as an operator
on the model fibre, for any basis of that fibre. -/
def along (γ : ℝ → M) (J : Set ℝ) (t : ℝ) : F →L[ℝ] F :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ F F (b.coord i).toContinuousLinearMap
    (column D e b γ J i t)

theorem along_apply (γ : ℝ → M) (J : Set ℝ) (t : ℝ) (v : F) :
    along D e b γ J t v =
      ∑ i, b.repr v i • e.continuousLinearMapAt ℝ (γ t)
        (D (e.localFrame b i) (γ t) (velocity I γ J t)) := by
  rw [along, sum_apply]
  rfl

variable [IsManifold I 1 M] [ContMDiffVectorBundle ∞ F V I]
    {γ : ℝ → M} {J : Set ℝ}

theorem velocity_smooth (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ J) (hJ : UniqueDiffOn ℝ J) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t => TotalSpace.mk' E (γ t) (velocity I γ J t)) J := by
  have hc : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) J :=
    contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const
  exact (hγ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hJ.uniqueMDiffOn).comp hc
    (fun _ ht => ht)

omit [Fintype ι] [FiniteDimensional ℝ F] in
theorem column_smooth (hD : ContMDiffCovariantDerivativeOn F ∞ D.toFun e.baseSet)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ J) (hJ : UniqueDiffOn ℝ J) (he : MapsTo γ J e.baseSet)
    (i : ι) : ContDiffOn ℝ ∞ (column D e b γ J i) J := by
  have hσ := e.contMDiffOn_localFrame_baseSet (I := I) ∞ b i
  have hd := hD.contMDiff (σ := e.localFrame b i) (by simpa using hσ)
  let s (t : ℝ) := D (e.localFrame b i) (γ t) (velocity I γ J t)
  let w (t : ℝ) := TotalSpace.mk' F (γ t) (s t)
  have hw : ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) ∞ w J :=
    ContMDiffOn.clm_bundle_apply (F₁ := E) (F₂ := F) (b := γ)
      (ϕ := fun t => D (e.localFrame b i) (γ t)) (v := velocity I γ J)
      (hd.comp hγ he) (velocity_smooth hγ hJ)
  have hm : MapsTo w J e.source := fun t ht => e.mem_source.mpr (he ht)
  have h := (Trivialization.contMDiffOn_iff (e := e) hm).mp hw
  refine (contMDiffOn_iff_contDiffOn.mp h.2).congr ?_
  intro t ht
  exact e.continuousLinearMapAt_apply_of_mem ℝ (he ht) _

theorem along_smooth (hD : ContMDiffCovariantDerivativeOn F ∞ D.toFun e.baseSet)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ J) (hJ : UniqueDiffOn ℝ J) (he : MapsTo γ J e.baseSet) :
    ContDiffOn ℝ ∞ (along D e b γ J) J := by
  unfold along
  exact ContDiffOn.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ F F (b.coord i).toContinuousLinearMap).contDiff.comp_contDiffOn
      (column_smooth D e b hD hγ hJ he i)

/-- Coordinates of a section along a curve, in the chosen bundle chart. -/
def coordinates (γ : ℝ → M) (X : ∀ t, V (γ t)) (t : ℝ) : F :=
  e.continuousLinearMapAt ℝ (γ t) (X t)

/-- The covariant derivative along the curve in the given frame. First
differentiate the coefficient vector, then add the frame derivative terms.
Both summands take values in the actual fibre at `γ t`. -/
def derivative (γ : ℝ → M) (J : Set ℝ) (X : ∀ t, V (γ t)) (t : ℝ) : V (γ t) :=
  e.symmL ℝ (γ t) (derivWithin (coordinates e γ X) J t) +
    ∑ i, b.repr (coordinates e γ X t) i • D (e.localFrame b i) (γ t) (velocity I γ J t)

omit [IsManifold I 1 M] [ContMDiffVectorBundle ∞ F V I] in
theorem derivative_zero {X : ∀ t, V (γ t)} {t : ℝ} (ht : t ∈ J)
    (hJ : UniqueDiffOn ℝ J) (he : γ t ∈ e.baseSet)
    (hd : HasDerivWithinAt (coordinates e γ X)
      (-(along D e b γ J t (coordinates e γ X t))) J t) :
    derivative D e b γ J X t = 0 := by
  rw [derivative, hd.derivWithin (hJ t ht), along_apply, map_neg, map_sum]
  simp only [map_smul, e.symmL_continuousLinearMapAt (R := ℝ) he, neg_add_cancel]

/-- On any closed interval in the chart the parallel section exists on
the entire interval. This includes data prescribed at either cap and
arbitrary finite model rank, including zero. -/
theorem parallel_section_Icc {a c s : ℝ} (hac : a < c)
    (hD : ContMDiffCovariantDerivativeOn F ∞ D.toFun e.baseSet)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc a c)) (he : MapsTo γ (Icc a c) e.baseSet)
    (hs : s ∈ Icc a c) (v : V (γ s)) :
    ∃ X : ∀ t, V (γ t), X s = v ∧
      ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) ∞
        (fun t => TotalSpace.mk' F (γ t) (X t)) (Icc a c) ∧
      ∀ t ∈ Icc a c, derivative D e b γ (Icc a c) X t = 0 := by
  letI := FiniteDimensional.complete ℝ F
  have hJ := uniqueDiffOn_Icc hac
  obtain ⟨z, hz, hzd, hze⟩ := linear_solution hac (along_smooth D e b hD hγ hJ he)
    hs (e.continuousLinearMapAt ℝ (γ s) v)
  let X (t : ℝ) := e.symmL ℝ (γ t) (z t)
  have hc : EqOn (coordinates e γ X) z (Icc a c) :=
    fun t ht => e.continuousLinearMapAt_symmL (R := ℝ) (he ht) _
  refine ⟨X, ?_, ?_, ?_⟩
  · unfold X
    rw [hz, e.symmL_continuousLinearMapAt (he hs)]
  · have hm : MapsTo (fun t => TotalSpace.mk' F (γ t) (X t)) (Icc a c) e.source :=
      fun _ ht => e.mem_source.mpr (he ht)
    refine (Trivialization.contMDiffOn_iff (e := e) hm).mpr
      ⟨hγ, contMDiffOn_iff_contDiffOn.mpr (hzd.congr ?_)⟩
    intro t ht
    exact (e.continuousLinearMapAt_apply_of_mem ℝ (he ht) (X t)).symm.trans (hc ht)
  · intro t ht
    apply derivative_zero D e b ht hJ (he ht)
    rw [hc ht]
    exact (hze t ht).congr_of_mem (fun _ hx => hc hx) ht

/-- A compact interval in a relative neighbourhood of an arbitrary time.
If one side is missing the corresponding endpoint is the given time. -/
private theorem window {s : ℝ} (hs : s ∈ J) (hJ : J.OrdConnected) (hne : J.Nontrivial)
    {A : Set ℝ} (hA : A ∈ 𝓝[J] s) :
    ∃ a c : ℝ, a < c ∧ s ∈ Icc a c ∧ Icc a c ⊆ J ∩ A ∧ Icc a c ∈ 𝓝[J] s := by
  obtain ⟨δ, hp, hd⟩ := Metric.mem_nhdsWithin_iff.mp hA
  obtain ⟨a, ha, hl, hla, hl'⟩ : ∃ a ∈ J, s - δ < a ∧ a ≤ s ∧
      (a = s → ∀ t ∈ J, s ≤ t) := by
    by_cases h : ∃ t ∈ J, t < s
    · obtain ⟨t, ht, hts⟩ := h
      obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hts (sub_lt_self _ hp))
      exact ⟨a, hJ.out ht hs ⟨(le_max_left _ _).trans ha.le, ha'.le⟩,
        (le_max_right _ _).trans_lt ha, ha'.le, fun h => (ha'.ne h).elim⟩
    · push Not at h
      exact ⟨s, hs, sub_lt_self _ hp, le_rfl, fun _ => h⟩
  obtain ⟨c, hc, hr, hrc, hr'⟩ : ∃ c ∈ J, c < s + δ ∧ s ≤ c ∧
      (s = c → ∀ t ∈ J, t ≤ s) := by
    by_cases h : ∃ t ∈ J, s < t
    · obtain ⟨t, ht, hst⟩ := h
      obtain ⟨c, hc, hc'⟩ := exists_between (lt_min hst (lt_add_of_pos_right _ hp))
      exact ⟨c, hJ.out hs ht ⟨hc.le, hc'.le.trans (min_le_left _ _)⟩,
        hc'.trans_le (min_le_right _ _), hc.le, fun h => (hc.ne h).elim⟩
    · push Not at h
      exact ⟨s, hs, lt_add_of_pos_right _ hp, le_rfl, fun _ => h⟩
  have hac : a < c := by
    by_contra! h
    obtain ⟨t, ht, hts⟩ := hne.exists_ne s
    exact hts (le_antisymm (hr' (hrc.antisymm (h.trans hla)) t ht)
      (hl' (hla.antisymm (hrc.trans h)) t ht))
  refine ⟨a, c, hac, ⟨hla, hrc⟩, ?_, ?_⟩
  · intro t ht
    refine ⟨hJ.out ha hc ht, hd ⟨?_, hJ.out ha hc ht⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · have h₁ : ∀ᶠ t in 𝓝[J] s, a ≤ t := by
      rcases hla.eq_or_lt with rfl | h
      · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono (hl' rfl)
      · exact (le_mem_nhds h).filter_mono nhdsWithin_le_nhds
    have h₂ : ∀ᶠ t in 𝓝[J] s, t ≤ c := by
      rcases hrc.eq_or_lt with rfl | h
      · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono (hr' rfl)
      · exact (ge_mem_nhds h).filter_mono nhdsWithin_le_nhds
    exact h₁.and h₂

/-- **Lemma 75.7** (`st:fm109-2:frames`). In every compatible bundle chart
at the initial time, a smooth curve admits a smooth parallel section with
any initial value, on a relative neighbourhood of that time. -/
theorem parallel_section_near {s : ℝ} (hs : s ∈ J) (hJ : J.OrdConnected)
    (hne : J.Nontrivial) (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ J)
    (he : γ s ∈ e.baseSet) (hD : ContMDiffCovariantDerivativeOn F ∞ D.toFun e.baseSet)
    (v : V (γ s)) :
    ∃ (K : Set ℝ) (X : ∀ t, V (γ t)), K ∈ 𝓝[J] s ∧ K ⊆ J ∧ MapsTo γ K e.baseSet ∧
      X s = v ∧ ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) ∞
        (fun t => TotalSpace.mk' F (γ t) (X t)) K ∧
      ∀ t ∈ K, derivative D e b γ K X t = 0 := by
  obtain ⟨a, c, hac, h₀, hK, hn⟩ := window hs hJ hne
    ((hγ.continuousOn s hs).preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds he))
  have hk := hK.trans inter_subset_left
  have hm : MapsTo γ (Icc a c) e.baseSet := hK.trans inter_subset_right
  obtain ⟨X, hX⟩ := parallel_section_Icc D e b hac hD (hγ.mono hk) hm h₀ v
  exact ⟨_, X, hn, hk, hm, hX⟩

end Curvature.Parallel
