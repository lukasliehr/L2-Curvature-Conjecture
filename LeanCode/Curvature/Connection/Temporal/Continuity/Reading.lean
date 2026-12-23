import Curvature.Connection.Temporal.Continuity.Coefficients

/-!
# Scalar entries of array paths

For `st:connection:temporal-norms:continuity`. The hypotheses and conclusions are paths of arrays in
`L^p` or in `H²`, the proof uses scalar fields. An `L^p` path of arrays gives one for every entry.
An `H²` path of smooth arrays gives `L^r` paths of the entries for `2 ≤ r ≤ ∞` and `L²` paths of
their first and second partial derivatives. An ordered second partial is one term of the multi-index
norm, so no factor occurs for an entry.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Coulomb.Window (LpPath)
open Sobolev (axis classicalGradient)
open Weighted (unweightedNorm)
open Mixed (unitIndex)

section Second

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {v : X → E} {I : Set ℝ} {V : ℝ → X → E}

omit [FiniteDimensional ℝ E] in
theorem array_gradient_smooth (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (classicalGradient v) :=
  contDiff_piLp' 2 fun _ => (hv.fderiv_right (by simp)).clm_apply contDiff_const

/-- An ordered second partial is bounded by the norm of `H²`. -/
theorem second_bound (hv : ContDiff ℝ ∞ v) (γ η : Fin 3) :
    eLpNorm (fun x => classicalGradient (classicalGradient v) x γ η) 2 volume ≤
      unweightedNorm ⊤ 2 v := by
  have h₁ := WaveAtlas.Spatial.gradient_partial (U := ⊤) hv.contDiffOn (unitIndex γ) η
  have h₂ := WaveAtlas.Spatial.gradient_partial (U := ⊤)
    (array_gradient_smooth hv).contDiffOn 0 γ
  simp only [zero_add,Weighted.derivative_zero,Weighted.vol_top] at h₁ h₂
  have he : (fun x => classicalGradient (classicalGradient v) x γ η) =ᵐ[volume]
      Weighted.derivative ⊤ (unitIndex γ + unitIndex η) v := by
    filter_upwards [h₁,h₂] with x h₁ h₂
    rw [h₁,h₂]
  obtain ⟨β,hβ⟩ : ∃ β : Weighted.JetIndex 2, β.val = unitIndex γ + unitIndex η :=
    ⟨⟨_,Weighted.mem_indices.mpr (by simp)⟩,rfl⟩
  rw [eLpNorm_congr_ae he,← hβ]
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top]
  exact Finset.single_le_sum
    (f := fun β : Weighted.JetIndex 2 => eLpNorm (Weighted.derivative ⊤ β.val v) 2 volume ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ β)

variable [MeasurableSpace E] [BorelSpace E]

/-- The second partials of an `H²` path with smooth slices are `L²` paths. -/
theorem h2_second (hs : ∀ t ∈ I, ContDiff ℝ ∞ (V t)) (h : HPath I 2 V) (γ η : Fin 3) :
    LpPath I 2 volume (fun t x => classicalGradient (classicalGradient (V t)) x γ η) ∧
      ∀ t ∈ I, eLpNorm (fun x => classicalGradient (classicalGradient (V t)) x γ η) 2 volume ≤
        unweightedNorm ⊤ 2 (V t) := by
  have hc {v : X → E} (hv : ContDiff ℝ ∞ v) :
      Continuous fun x => classicalGradient (classicalGradient v) x γ η :=
    (PiLp.continuous_apply 2 _ η).comp ((PiLp.continuous_apply 2 _ γ).comp
      (array_gradient_smooth (array_gradient_smooth hv)).continuous)
  refine ⟨⟨fun t ht => (hc (hs t ht)).measurable,fun t ht => (second_bound (hs t ht) γ η).trans_lt
    (Elliptic.ReferenceChart.mem_iff.mp (h.mem t ht)).2,fun t ht => ?_⟩,
    fun t ht => second_bound (hs t ht) γ η⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.continuous t ht)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have he : ((fun x => classicalGradient (classicalGradient (V s)) x γ η) -
      fun x => classicalGradient (classicalGradient (V t)) x γ η) =
        fun x => classicalGradient (classicalGradient (V s - V t)) x γ η := by
    rw [Sobolev.classicalGradient_sub (hs s hs') (hs t ht),Sobolev.classicalGradient_sub
      (array_gradient_smooth (hs s hs')) (array_gradient_smooth (hs t ht))]
    rfl
  rw [he]
  exact second_bound ((hs s hs').sub (hs t ht)) γ η

end Second

section Projections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : ℝ → X → E} {S : Slab} {p : ℝ≥0∞} {B : ℝ≥0∞}

/-- A contraction to the reals keeps paths and bounds. -/
theorem contraction_path (T : E →L[ℝ] ℝ) (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (h : LpPath S.J p volume V)
    {K : ℝ≥0} (hB : ∀ t ∈ S.J, eLpNorm (V t) p volume ≤ K) {f : Event → ℝ}
    (hf : ∀ t ∈ S.J, ∀ x : X, f (t,x) = T (V t x)) : Ctl S K p f := by
  have hb (v : X → E) : eLpNorm (fun x => T (v x)) p volume ≤ eLpNorm v p volume :=
    eLpNorm_mono fun x => hT (v x)
  have he (t : ℝ) (ht : t ∈ S.J) : (fun x : X => T (V t x)) = fun x => f (t,x) :=
    funext fun x => (hf t ht x).symm
  refine ⟨path_congr ⟨fun t ht => T.continuous.measurable.comp (h.borel t ht),fun t ht =>
    (hb (V t)).trans_lt (h.finite t ht),fun t ht => ?_⟩ he,fun t ht => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.continuous t ht)
      (fun _ => zero_le) fun s => ?_
    refine le_trans (le_of_eq (congrArg (fun w => eLpNorm w p volume) (funext fun x => ?_)))
      (hb (V s - V t))
    exact (map_sub T _ _).symm
  · rw [← he t ht]
    exact (hb (V t)).trans (hB t ht)

end Projections

variable {κ : Type*} [Fintype κ] {S : Slab} {F : Event → EuclideanSpace ℝ κ} {p : ℝ≥0∞} {B : ℝ}

theorem component_smooth (hF : ChartSmooth S.Ω F) (k : κ) : ChartSmooth S.Ω fun z => F z k :=
  hF.map (EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).contDiff

/-- The derivative of an entry is the entry of the derivative. -/
theorem component_der (hF : ChartSmooth S.Ω F) (v : Event) (k : κ) {z : Event} (hz : z ∈ S.Ω) :
    fderivWithin ℝ F S.Ω z v k = S.der v (fun y => F y k) z := by
  have h := ((EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
    z (hF.has hz)).fderivWithin (S.unique z hz)
  exact (DFunLike.congr_fun h v).symm

section Slices

variable (hF : ChartSmooth S.Ω F) {t : ℝ} (ht : t ∈ S.J)
include hF ht

theorem array_slice_smooth : ContDiff ℝ ∞ fun x : X => F (t,x) := leaf_smooth hF (S.mem t ht)

theorem component_gradient (x : X) (γ : Fin 3) (k : κ) :
    classicalGradient (fun y => F (t,y)) x γ k = S.dx γ (fun z => F z k) (t,x) :=
  (congrArg (fun w : EuclideanSpace ℝ κ => w k) (space_eq hF (S.mem t ht) x (axis γ))).trans
    (component_der hF _ k (S.mem t ht x))

theorem component_hessian (x : X) (γ η : Fin 3) (k : κ) :
    classicalGradient (classicalGradient fun y => F (t,y)) x γ η k =
      S.dx γ (S.dx η fun z => F z k) (t,x) := by
  let T : Sobolev.Gradient 3 (EuclideanSpace ℝ κ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp
      (PiLp.proj 2 (fun _ : Fin 3 => EuclideanSpace ℝ κ) η)
  have h := Initial.PhysicalTransfer.gradient_map
    (array_gradient_smooth (array_slice_smooth hF ht)) T x γ
  have he : (T ∘ classicalGradient fun y => F (t,y)) = fun y => S.dx η (fun z => F z k) (t,y) :=
    funext fun y => component_gradient hF ht y η k
  rw [he] at h
  exact h.symm.trans (Slab.slice_gradient ht (Slab.der_smooth (component_smooth hF k)) x γ)

end Slices

theorem entry_norm (v : EuclideanSpace ℝ κ) (k : κ) :
    ‖(EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ) v‖ ≤ ‖v‖ := PiLp.norm_apply_le v k

/-- The common bound for the entries. -/
def entryCost (B : ℝ) : ℝ≥0 := (sobolevCost * B).toNNReal

theorem le_entryCost (hB : 0 ≤ B) : ENNReal.ofReal B ≤ entryCost B :=
  ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hB one_le_sobolevCost)

theorem mul_le_entryCost {N : ℝ≥0∞} (h : N ≤ ENNReal.ofReal B) :
    ENNReal.ofReal sobolevCost * N ≤ entryCost B := by
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (zero_le_one.trans one_le_sobolevCost)]
  rfl

/-- The entries of an `L^p` path. -/
theorem path_entry (hB : 0 ≤ B) (h : LpPath S.J p volume fun t (x : X) => F (t,x))
    (hb : ∀ t ∈ S.J, eLpNorm (fun x : X => F (t,x)) p volume ≤ ENNReal.ofReal B) (k : κ) :
    Ctl S (entryCost B) p fun z => F z k :=
  contraction_path (EuclideanSpace.proj k) (fun v => entry_norm v k) h
    (fun t ht => (hb t ht).trans (le_entryCost hB)) fun _ _ _ => rfl

/-- The entries of an `H²` path and their first and second partials. -/
theorem sobolev_entry (hB : 0 ≤ B) (hF : ChartSmooth S.Ω F)
    (h : HPath S.J 2 fun t (x : X) => F (t,x))
    (hb : ∀ t ∈ S.J, unweightedNorm ⊤ 2 (fun x : X => F (t,x)) ≤ ENNReal.ofReal B) (k : κ) :
    (∀ r : ℝ≥0∞, 2 ≤ r → Ctl S (entryCost B) r fun z => F z k) ∧
      (∀ γ, Ctl S (entryCost B) 2 (S.dx γ fun z => F z k)) ∧
      ∀ γ η, Ctl S (entryCost B) 2 (S.dx γ (S.dx η fun z => F z k)) := by
  have hs (t : ℝ) (ht : t ∈ S.J) := array_slice_smooth hF ht
  refine ⟨fun r hr => ?_,fun γ => ?_,fun γ η => ?_⟩
  · obtain ⟨h₁,h₂⟩ := h2_path (fun t ht => (hs t ht).continuous.measurable) h hr
    exact contraction_path (EuclideanSpace.proj k) (fun v => entry_norm v k) h₁
      (fun t ht => (h₂ t ht).trans (mul_le_entryCost (hb t ht))) fun _ _ _ => rfl
  · obtain ⟨h₁,h₂⟩ := h2_gradient hs h
    exact contraction_path ((EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp
      (PiLp.proj 2 (fun _ : Fin 3 => EuclideanSpace ℝ κ) γ))
      (fun v => (entry_norm _ k).trans (PiLp.norm_apply_le v γ)) h₁
      (fun t ht => ((h₂ t ht).trans (hb t ht)).trans (le_entryCost hB))
      fun t ht x => (component_gradient hF ht x γ k).symm
  · obtain ⟨h₁,h₂⟩ := h2_second hs h γ η
    exact contraction_path (EuclideanSpace.proj k) (fun v => entry_norm v k) h₁
      (fun t ht => ((h₂ t ht).trans (hb t ht)).trans (le_entryCost hB))
      fun t ht x => (component_hessian hF ht x γ η k).symm

/-- The entries of an array whose gradient is an `H²` path. -/
theorem gradient_entry (hB : 0 ≤ B) (hF : ChartSmooth S.Ω F)
    (h : HPath S.J 2 fun t => classicalGradient fun x : X => F (t,x))
    (hb : ∀ t ∈ S.J, unweightedNorm ⊤ 2 (classicalGradient fun x : X => F (t,x)) ≤
      ENNReal.ofReal B) (k : κ) (γ : Fin 3) :
    (∀ r : ℝ≥0∞, 2 ≤ r → Ctl S (entryCost B) r (S.dx γ fun z => F z k)) ∧
      ∀ η, Ctl S (entryCost B) 2 (S.dx η (S.dx γ fun z => F z k)) := by
  have hs (t : ℝ) (ht : t ∈ S.J) := array_gradient_smooth (array_slice_smooth hF ht)
  let T : Sobolev.Gradient 3 (EuclideanSpace ℝ κ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp
      (PiLp.proj 2 (fun _ : Fin 3 => EuclideanSpace ℝ κ) γ)
  have hT (v : Sobolev.Gradient 3 (EuclideanSpace ℝ κ)) : ‖T v‖ ≤ ‖v‖ :=
    (entry_norm _ k).trans (PiLp.norm_apply_le v γ)
  refine ⟨fun r hr => ?_,fun η => ?_⟩
  · obtain ⟨h₁,h₂⟩ := h2_path (fun t ht => (hs t ht).continuous.measurable) h hr
    exact contraction_path T hT h₁ (fun t ht => (h₂ t ht).trans (mul_le_entryCost (hb t ht)))
      fun t ht x => (component_gradient hF ht x γ k).symm
  · obtain ⟨h₁,h₂⟩ := h2_gradient hs h
    exact contraction_path (T.comp (PiLp.proj 2
      (fun _ : Fin 3 => Sobolev.Gradient 3 (EuclideanSpace ℝ κ)) η))
      (fun v => (hT _).trans (PiLp.norm_apply_le v η)) h₁
      (fun t ht => ((h₂ t ht).trans (hb t ht)).trans (le_entryCost hB))
      fun t ht x => (component_hessian hF ht x η γ k).symm

/-- An array with controlled entries is a path with the sum of the bounds. -/
theorem array_of_entries (hp : 1 ≤ p) {K : ℝ≥0} (h : ∀ k, Ctl S K p fun z => F z k) :
    LpPath S.J p volume (fun t (x : X) => F (t,x)) ∧
      ∀ t ∈ S.J, eLpNorm (fun x : X => F (t,x)) p volume ≤ Fintype.card κ * K := by
  refine ⟨(array_path hp).mpr fun k => (h k).1,fun t ht => ?_⟩
  refine ((array_norms hp fun k => (h k).1.borel t ht).2.trans
    (Finset.sum_le_sum fun k _ => (h k).2 t ht)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Curvature.Connection.Temporal.Continuity
