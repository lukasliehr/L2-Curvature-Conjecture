import Curvature.Connection.Temporal.Continuity.Estimate
import Curvature.Connection.Temporal.Continuity.Validity

/-!
# Time-continuous norms of the temporal connection

Proposition `st:connection:temporal-norms:continuity`. The array hypotheses give the scalar
hypotheses of the model, and the scalar conclusions give the seven array paths with one constant
that depends only on the ellipticity ratio and the bound of the hypotheses. A path on a compact
interval is bounded, so the continuity follows from the estimate. The volume density lies between
`Λ^{-3/2}` and `Λ^{3/2}` and is the same on all leaves.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Coulomb.Window (LpPath pathNorm densityMeasure)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient)
open Weighted (unweightedNorm)
open FrameAlgebra (temporalFamily)

universe u v w

theorem Ctl.congr {S : Slab} {K : ℝ≥0} {p : ℝ≥0∞} {f h : Event → ℝ} (hf : Ctl S K p f)
    (he : EqOn f h S.Ω) : Ctl S K p h :=
  ⟨path_congr hf.1 fun _ ht => Slab.slice_congr ht he,
    fun t ht => Slab.slice_congr ht he ▸ hf.2 t ht⟩

/-- An array with smooth entries is smooth. -/
theorem array_smooth {κ : Type*} [Fintype κ] {Ω : Set Event} {f : κ → Event → ℝ}
    (hf : ∀ k, ChartSmooth Ω (f k)) :
    ChartSmooth Ω fun z => (WithLp.toLp 2 fun k => f k z : EuclideanSpace ℝ κ) := by
  classical
  refine ChartSmooth.congr (.sum Finset.univ fun k _ => (hf k).smul
    (.const (EuclideanSpace.single k (1:ℝ)))) fun z _ => ?_
  ext j
  have h := map_sum (EuclideanSpace.proj j : EuclideanSpace ℝ κ →L[ℝ] ℝ)
    (fun k => f k z • EuclideanSpace.single k (1:ℝ)) Finset.univ
  refine Eq.trans ?_ h.symm
  change f j z = ∑ k, f k z * (EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ κ) j
  simp

variable {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b : ℝ} (N : NormalProduct C a b) {Λ c B : ℝ}

section Hypotheses

variable {N} {κ : Type} [Fintype κ] {F : Event → EuclideanSpace ℝ κ}

theorem dot_component (hF : ChartSmooth N.Ω F) (k : κ) :
    EqOn (fun z => dot N.Ω F z k) (N.model.dt fun z => F z k) N.Ω :=
  fun _ hz => component_der (S := N.model.toSlab) hF _ k hz

theorem dot_array (hF : ChartSmooth N.Ω F) : ChartSmooth N.Ω (dot N.Ω F) :=
  dot_smooth hF N.chart.unique

/-- The hypotheses of the proposition give the scalar hypotheses of the model. -/
theorem model_given (hB : 0 ≤ B) (hI : InputPaths N) (hb : InputBounds N B) :
    N.model.Given (Ctl N.model.toSlab (entryCost B)) := by
  have s₁ : ChartSmooth N.Ω (metricArray N) := array_smooth fun k => metric_component N k.1 k.2
  have s₂ : ChartSmooth N.Ω (inverseLapse N) :=
    array_smooth fun _ => N.chart.smooth_n.inv fun _ hz => (N.chart.n_pos hz).ne'
  have s₃ : ChartSmooth N.Ω (frameArray N) := array_smooth fun k => frame_component N k.1 k.2
  have s₄ : ChartSmooth N.Ω (spaceArray N) :=
    array_smooth fun k => N.chart.entry_smooth k.1.succ k.2.1 k.2.2
  have s₅ : ChartSmooth N.Ω (timeEntries N) := array_smooth fun k => N.chart.entry_smooth 0 k.1 k.2
  have s₆ : ChartSmooth N.Ω (accelArray N) := array_smooth fun i =>
    (log_smooth N).along N.chart.unique ((ChartSmooth.const _).pair (N.chart.smooth_frame i))
  have hd {κ : Type} [Fintype κ] {F : Event → EuclideanSpace ℝ κ} (hF : ChartSmooth N.Ω F)
      (k : κ) (γ : Fin 3) : EqOn (N.model.dx γ fun z => dot N.Ω F z k)
        (N.model.dx γ (N.model.dt fun z => F z k)) N.Ω := Slab.der_congr (dot_component hF k)
  constructor
  case lapse => exact path_entry (S := N.model.toSlab) hB hI.lapse.1 hb.lapse.1 ()
  case inverse =>
    exact ⟨path_entry (S := N.model.toSlab) hB hI.inverse_lapse.1 hb.inverse_lapse.1 (),
      (path_entry (S := N.model.toSlab) hB hI.inverse_lapse.2 hb.inverse_lapse.2 ()).congr
        (dot_component s₂ ())⟩
  case metric =>
    exact fun α β => path_entry (S := N.model.toSlab) hB hI.metric.1 hb.metric.1 (α,β)
  case frame =>
    exact fun i α => ⟨path_entry (S := N.model.toSlab) hB hI.frame.1 hb.frame.1 (i,α),
      (path_entry (S := N.model.toSlab) hB hI.frame.2 hb.frame.2 (i,α)).congr
        (dot_component s₃ (i,α))⟩
  case frame_part =>
    intro i α γ
    have h := (gradient_entry (S := N.model.toSlab) hB s₃ hI.frame_gradient hb.frame_gradient
      (i,α) γ).1
    exact ⟨h 2 le_rfl,h ⊤ le_top⟩
  case space =>
    intro i α β
    have h := (sobolev_entry (S := N.model.toSlab) hB s₄ hI.space.1 hb.space.1 (i,α,β)).1
    exact ⟨h 2 le_rfl,h ⊤ le_top⟩
  case space_dot =>
    intro i α β
    have h := (sobolev_entry (S := N.model.toSlab) hB (dot_array s₄) hI.space.2 hb.space.2
      (i,α,β)).1
    exact ⟨(h 2 le_rfl).congr (dot_component s₄ _),(h ⊤ le_top).congr (dot_component s₄ _)⟩
  case space_second =>
    exact fun i α β => ((path_entry (S := N.model.toSlab) hB hI.space_second hb.space_second
      (i,α,β)).congr (dot_component (dot_array s₄) _)).congr
        (Slab.der_congr (dot_component s₄ (i,α,β)))
  case space_part =>
    intro i α β γ
    exact ⟨(sobolev_entry (S := N.model.toSlab) hB s₄ hI.space.1 hb.space.1 (i,α,β)).2.1 γ,
      ((sobolev_entry (S := N.model.toSlab) hB (dot_array s₄) hI.space.2 hb.space.2
        (i,α,β)).2.1 γ).congr (hd s₄ _ γ)⟩
  case space_hessian =>
    exact fun i α β γ η =>
      (sobolev_entry (S := N.model.toSlab) hB s₄ hI.space.1 hb.space.1 (i,α,β)).2.2 γ η
  case accel =>
    intro i
    have h := (sobolev_entry (S := N.model.toSlab) hB s₆ hI.accel.1 hb.accel.1 i).1
    exact ⟨h 2 le_rfl,h ⊤ le_top⟩
  case accel_dot =>
    intro i
    have h := (sobolev_entry (S := N.model.toSlab) hB (dot_array s₆) hI.accel.2 hb.accel.2 i).1
    exact ⟨(h 2 le_rfl).congr (dot_component s₆ _),(h ⊤ le_top).congr (dot_component s₆ _)⟩
  case time =>
    exact fun α β => ⟨path_entry (S := N.model.toSlab) hB hI.time.1 hb.time.1 (α,β),
      (path_entry (S := N.model.toSlab) hB hI.time.2 hb.time.2 (α,β)).congr
        (dot_component s₅ (α,β))⟩
  case time_part =>
    intro α β γ
    have h := (gradient_entry (S := N.model.toSlab) hB s₅ hI.time_gradient.1 hb.time_gradient.1
      (α,β) γ).1
    exact ⟨h 2 le_rfl,h ⊤ le_top⟩
  case time_part_dot =>
    intro α β γ
    have h := (gradient_entry (S := N.model.toSlab) hB (dot_array s₅) hI.time_gradient.2
      hb.time_gradient.2 (α,β) γ).1
    exact ⟨(h 2 le_rfl).congr (hd s₅ _ γ),(h ⊤ le_top).congr (hd s₅ _ γ)⟩
  case time_hessian =>
    exact fun α β γ η => ⟨(gradient_entry (S := N.model.toSlab) hB s₅ hI.time_gradient.1
      hb.time_gradient.1 (α,β) η).2 γ,((gradient_entry (S := N.model.toSlab) hB (dot_array s₅)
        hI.time_gradient.2 hb.time_gradient.2 (α,β) η).2 γ).congr
          (Slab.der_congr (hd s₅ (α,β) η))⟩

end Hypotheses

/-- Continuity and a bound by the number of entries. -/
def Sized (a b : ℝ) (K : ℝ≥0) {κ : Type} [Fintype κ] (p : ℝ≥0∞)
    (V : ℝ → X → EuclideanSpace ℝ κ) : Prop :=
  LpPath (Icc a b) p volume V ∧ ∀ s ∈ Icc a b, eLpNorm (V s) p volume ≤ Fintype.card κ * K

/-- The scalar conclusions give the seven array paths. -/
theorem outputs_sized {K : ℝ≥0} (h : N.model.Found (Ctl N.model.toSlab K)) :
    Outputs N (Sized a b K) := by
  have one {p : ℝ≥0∞} (hp : p ≠ ⊤) (h : 1 ≤ p.toReal) : 1 ≤ p :=
    exponent_le ENNReal.one_ne_top hp (by simpa using h)
  have e₁ (i : Fin 3) (k : Fin 4 × Fin 4) :
      (fun z => frameD N (timeEntries N) z (i,k)) = N.model.along i (N.model.A 0 k.1 k.2) :=
    (model_along N i _).symm
  have e₂ (i j : Fin 3) (k : Fin 4 × Fin 4) :
      (fun z => frameD N (frameD N (timeEntries N)) z (i,j,k)) =
        N.model.along i (N.model.along j (N.model.A 0 k.1 k.2)) := by
    rw [← e₁ j k]
    exact (model_along N i _).symm
  have s₅ : ChartSmooth N.Ω (timeEntries N) := array_smooth fun k => N.chart.entry_smooth 0 k.1 k.2
  have e₃ (k : Fin 4 × Fin 4) : EqOn (N.model.normal (N.model.A 0 k.1 k.2))
      (fun z => normalD N (timeEntries N) z k) N.Ω := fun z hz =>
    congrArg ((N.chart.n z)⁻¹ * ·) (dot_component s₅ k hz).symm
  have e₄ (i : Fin 3) (k : Fin 4 × Fin 4) :
      EqOn (N.model.along i (N.model.normal (N.model.A 0 k.1 k.2)))
        (fun z => frameD N (normalD N (timeEntries N)) z (i,k)) N.Ω := by
    intro z hz
    refine Eq.trans ?_ (congrFun (model_along N i
      fun z => normalD N (timeEntries N) z k) z)
    exact Finset.sum_congr rfl fun γ _ => congrArg (N.model.e i γ z * ·)
      (Slab.der_congr (S := N.model.toSlab) (e₃ k) hz)
  constructor
  case four => exact array_of_entries (S := N.model.toSlab) (by norm_num) fun k => h.four k.1 k.2
  case top => exact array_of_entries (S := N.model.toSlab) le_top fun k => h.top k.1 k.2
  case first_two =>
    exact array_of_entries (S := N.model.toSlab) one_le_two fun k =>
      e₁ k.1 k.2 ▸ h.first_two k.1 k.2.1 k.2.2
  case first_three =>
    exact array_of_entries (S := N.model.toSlab) (by norm_num) fun k =>
      e₁ k.1 k.2 ▸ h.first_three k.1 k.2.1 k.2.2
  case second =>
    exact array_of_entries (S := N.model.toSlab) (one (by finiteness) (by norm_num)) fun k =>
      e₂ k.1 k.2.1 k.2.2 ▸ h.second k.1 k.2.1 k.2.2.1 k.2.2.2
  case normal =>
    exact array_of_entries (S := N.model.toSlab) (one (by finiteness) (by norm_num)) fun k =>
      (h.normal k.1 k.2).congr (e₃ k)
  case normal_gradient =>
    exact array_of_entries (S := N.model.toSlab) (one (by finiteness) (by norm_num)) fun k =>
      (h.normal_gradient k.1 k.2.1 k.2.2).congr (e₄ k.1 k.2)

/-! ### Bounds from compactness -/

section Compact

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {V : ℝ → X → G}

theorem lpPath_eventually [MeasurableSpace G] [BorelSpace G] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : LpPath (Icc a b) p volume V) :
    ∀ᶠ B : ℝ in atTop, ∀ s ∈ Icc a b, eLpNorm (V s) p volume ≤ ENNReal.ofReal B := by
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  haveI : ProperSpace G := FiniteDimensional.proper ℝ G
  obtain ⟨w,hw,hc⟩ := (Coulomb.Window.lpPath_iff h.borel).mp h
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  filter_upwards [eventually_ge_atTop K] with B hB s hs
  rw [← eLpNorm_congr_ae (hw s hs),← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hK s hs).trans hB)

theorem hPath_eventually (hab : a ≤ b) (h : HPath (Icc a b) 2 V) :
    ∀ᶠ B : ℝ in atTop, ∀ s ∈ Icc a b, unweightedNorm ⊤ 2 (V s) ≤ ENNReal.ofReal B := by
  obtain ⟨F,hc,hF⟩ := (hPath_iff hab).mp h
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ((path_zero_iff hab).mp hc)
  filter_upwards [eventually_ge_atTop K] with B hB s hs
  rw [Elliptic.ReferenceChart.squareMap_norm (hF s hs),← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    (((Elliptic.ReferenceChart.square_bounds (F s)).1.trans (hK s hs)).trans hB)

end Compact

/-- The input paths on the compact interval have a common bound. -/
theorem inputs_eventually (hI : InputPaths N) : ∀ᶠ B : ℝ in atTop, InputBounds N B := by
  have h₆ : (1 : ℝ≥0∞) ≤ 6 := by norm_num
  filter_upwards [lpPath_eventually le_top hI.metric.1,lpPath_eventually le_top hI.metric.2,
    lpPath_eventually le_top hI.inverse.1,lpPath_eventually le_top hI.inverse.2,
    lpPath_eventually le_top hI.lapse.1,lpPath_eventually le_top hI.lapse.2,
    lpPath_eventually le_top hI.inverse_lapse.1,lpPath_eventually le_top hI.inverse_lapse.2,
    lpPath_eventually le_top hI.frame.1,lpPath_eventually le_top hI.frame.2,
    hPath_eventually N.le hI.metric_gradient,hPath_eventually N.le hI.frame_gradient,
    hPath_eventually N.le hI.space.1,hPath_eventually N.le hI.space.2,
    hPath_eventually N.le hI.accel.1,hPath_eventually N.le hI.accel.2,
    lpPath_eventually one_le_two hI.space_second,lpPath_eventually h₆ hI.time.1,
    lpPath_eventually h₆ hI.time.2,hPath_eventually N.le hI.time_gradient.1,
    hPath_eventually N.le hI.time_gradient.2] with B h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ k₁ k₂ k₃ k₄ k₅ k₆ k₇
      k₈ k₉ l₁ l₂ l₃
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,⟨h₇,h₈⟩,⟨h₉,k₁⟩,k₂,k₃,⟨k₄,k₅⟩,⟨k₆,k₇⟩,k₈,⟨k₉,l₁⟩,⟨l₂,l₃⟩⟩

/-! ### The fixed measure and the sum of the norms -/

/-- The norms for the density are at most `h` times those for `dx`. -/
theorem density_le {ρ : X → ℝ} {l h : ℝ} (hl₀ : 0 < l) (hl : ∀ x, l ≤ ρ x) (hh : ∀ x, ρ x ≤ h)
    (h₁ : 1 ≤ h) {p : ℝ≥0∞} (hp : 1 ≤ p) {G : Type*} [NormedAddCommGroup G] (V : X → G) :
    eLpNorm V p (densityMeasure ρ) ≤ ENNReal.ofReal h * eLpNorm V p volume := by
  have h₂ : 1 ≤ ENNReal.ofReal h := ENNReal.one_le_ofReal.mpr h₁
  rcases eq_or_ne p ⊤ with rfl | hp'
  · rw [Coulomb.Window.density_norm_top hl₀ hl V]
    exact le_mul_of_one_le_left' h₂
  · refine (Coulomb.Window.density_norm hp' hl hh V).2.trans (mul_le_mul_left ?_ _)
    have h₃ : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
    exact (ENNReal.rpow_le_rpow_of_exponent_le h₂
      ((div_le_one (zero_lt_one.trans_le h₃)).mpr h₃)).trans_eq (ENNReal.rpow_one _)

theorem Outputs.mono {N : NormalProduct C a b}
    {L L' : ∀ {κ : Type} [Fintype κ], ℝ≥0∞ → (ℝ → X → EuclideanSpace ℝ κ) → Prop}
    (h : Outputs N L) (hL : ∀ {κ : Type} [Fintype κ] (p : ℝ≥0∞) (V : ℝ → X → EuclideanSpace ℝ κ),
      1 ≤ p → L p V → L' p V) : Outputs N L' where
  four := hL _ _ (by norm_num) h.four
  top := hL _ _ le_top h.top
  first_two := hL _ _ one_le_two h.first_two
  first_three := hL _ _ (by norm_num) h.first_three
  second := hL _ _ (exponent_le (by simp) (by finiteness) (by norm_num)) h.second
  normal := hL _ _ (exponent_le (by simp) (by finiteness) (by norm_num)) h.normal
  normal_gradient := hL _ _ (exponent_le (by simp) (by finiteness) (by norm_num)) h.normal_gradient

/-- The sum over the 336 entries of the seven arrays. -/
theorem outputSum_le {N : NormalProduct C a b} {μ : Measure X} {K : ℝ≥0∞}
    (h : Outputs N fun {κ : Type} [Fintype κ] p (V : ℝ → X → EuclideanSpace ℝ κ) =>
      ∀ s ∈ Icc a b, eLpNorm (V s) p μ ≤ Fintype.card κ * K) : outputSum N μ ≤ 336 * K := by
  have hs {κ : Type} [Fintype κ] {p : ℝ≥0∞} {V : ℝ → X → EuclideanSpace ℝ κ}
      (h : ∀ s ∈ Icc a b, eLpNorm (V s) p μ ≤ Fintype.card κ * K) :
      pathNorm (Icc a b) p μ V ≤ Fintype.card κ * K := iSup₂_le h
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hs h.four)
    (hs h.top)) (hs h.first_two)) (hs h.first_three)) (hs h.second)) (hs h.normal))
      (hs h.normal_gradient)).trans_eq ?_
  simp only [Fintype.card_prod,Fintype.card_fin,← add_mul]
  norm_num

/-- The volume of every leaf is the fixed measure. -/
theorem leaf_measure {s t₀ : ℝ} (hs : s ∈ Icc a b) (ht : t₀ ∈ Icc a b) :
    Harmonic.volumeMeasure (N.chart.leaf_riemannian (N.mem hs)) =
      densityMeasure fun x => N.chart.ρ (t₀,x) := by
  rw [N.chart.leaf_volume (N.mem hs),densityMeasure]
  exact congrArg _ (funext fun x => by rw [N.density_constant hs ht x])

/-- The bounds of the density for the fixed measure. -/
theorem fixed_density (hP : Pointwise N Λ c) {t₀ : ℝ} (ht : t₀ ∈ Icc a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {G : Type*} [NormedAddCommGroup G] (V : X → G) :
    eLpNorm V p (densityMeasure fun x => N.chart.ρ (t₀,x)) ≤
      ENNReal.ofReal (Λ ^ (3/2 : ℝ)) * eLpNorm V p volume :=
  density_le (Real.rpow_pos_of_pos (inv_pos.mpr (zero_lt_one.trans_le hP.ratio)) (3/2))
    (fun x => (density_form hP ht x).1) (fun x => (density_form hP ht x).2.1)
    (Real.one_le_rpow hP.ratio (by norm_num)) hp V

/-- **Proposition `st:connection:temporal-norms:continuity`.** The constant depends only on the
ellipticity ratio, the lower bound of the lapse and the bound of the input suprema. -/
theorem temporal_norms :
    (∀ Λ c B : ℝ, ∃ K : ℝ, ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
      {t : M → ℝ} (C : Setting I g t), BoundStatement C Λ c B K) ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t), ContinuityStatement C := by
  obtain ⟨L,-,-,hL⟩ := temporal_connection.{u,v,w}
  have key (Λ B : ℝ) (hB : 0 ≤ B) : ∃ K : ℝ≥0, ∀ {E : Type v} {H : Type w} {M : Type u}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
      [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
      {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t} {a b c : ℝ} (N : NormalProduct C a b),
        Pointwise N Λ c → InputPaths N → InputBounds N B → Outputs N (Sized a b K) := by
    obtain ⟨K,hK⟩ := Model.estimate L Λ (entryCost B)
    exact ⟨K,fun N hP hI hb => outputs_sized N (hK N.model
      (model_valid N hP (hL _ N.vacuum N.coulomb).1) (model_given hB hI hb))⟩
  refine ⟨fun Λ c B => ?_,fun C a b N Λ c hP hI => ?_⟩
  · obtain ⟨K,hK⟩ := key Λ (max B 0) (le_max_right _ _)
    refine ⟨Λ ^ (3/2 : ℝ) * (336 * K),fun C a b N hP hI hb => ?_⟩
    have hb' : InputBounds N (max B 0) := by
      have he : ENNReal.ofReal (max B 0) = ENNReal.ofReal B := by
        rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
      rwa [InputBounds,he]
    have h := hK N hP hI hb'
    have h₁ : 1 ≤ Λ ^ (3/2 : ℝ) := Real.one_le_rpow hP.ratio (by norm_num)
    have he : ENNReal.ofReal (Λ ^ (3/2 : ℝ) * (336 * K)) =
        ENNReal.ofReal (Λ ^ (3/2 : ℝ)) * (336 * K) := by
      rw [ENNReal.ofReal_mul (zero_le_one.trans h₁),ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_coe_nnreal]
      norm_num
    rw [he]
    refine ⟨(outputSum_le (h.mono fun p V _ h => h.2)).trans
      (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr h₁)),fun t₀ ht => ?_⟩
    rw [mul_left_comm]
    refine outputSum_le (h.mono fun p V hp h s hs => ?_)
    refine (fixed_density N hP ht hp (V s)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (h.2 s hs) _
  · obtain ⟨B,hB,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and (inputs_eventually N hI)).exists
    obtain ⟨K,hK⟩ := key Λ B hB
    have h := hK N hP hI hb
    exact ⟨h.mono fun p V _ h => h.1,fun t₀ ht => ⟨h.mono fun p V hp h =>
      h.1.of_le ENNReal.ofReal_ne_top fun f => fixed_density N hP ht hp f,
        fun s hs => leaf_measure N hs ht⟩⟩

end Curvature.Connection.Temporal.Continuity
