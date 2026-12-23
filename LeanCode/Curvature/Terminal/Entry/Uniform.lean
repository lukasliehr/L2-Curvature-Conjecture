import Curvature.Coulomb.Window.BoundedDerivatives
import Curvature.Coulomb.Window.Inclusions.Second
import Curvature.Recovery.LapseStep.Uniform

/-!
# Uniform bounds and uniform tails on a compact time interval

For Lemma `st:a20-reference-buffer:coefficients`. The partial derivatives of a jointly smooth field
on `[0,a] × ℝ³` are bounded on `[0,a] × B̄_ρ`. If their `L²` norms on `{|x| > ρ}` are bounded on the
interval, the field is bounded in every `H^m`. A continuous path of functions which vanish at
infinity has uniform tails on a compact interval, in particular a path into `H²`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Terminal.Entry

open Connection.Buffer (Tuple)
open Coulomb.Window (SobolevPath)
open Mixed (derivs)
open Recovery.LapseStep (UniformSobolev)
open Sobolev (L2Class axis classicalGradient)
open Weighted (JetIndex X)

/-- The spatial gradient of a jointly smooth field is jointly smooth. -/
theorem gradient_joint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → X → V}
    {a : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (Icc 0 a ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => classicalGradient (f z.1) z.2) (Icc 0 a ×ˢ univ) := by
  refine (contDiffOn_piLp 2).mpr fun i => ?_
  refine (Coulomb.Window.spatial_smooth ha hf (0 + Mixed.unitIndex i)).congr fun z hz => ?_
  have hs : ContDiffOn ℝ ∞ (f z.1) univ :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => ⟨hz.1,mem_univ _⟩
  refine Eq.trans ?_ (Mixed.derivs_step axis hs isOpen_univ 0 i (mem_univ z.2)).symm
  rw [Mixed.derivs_zero]
  rfl

section Bounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} {f : ℝ → X → V}

/-- Smooth functions with common `L²` bounds of the partial derivatives are bounded in `H^m`. -/
theorem uniformSobolev_of_partials {J : Set ℝ} (hf : ∀ t ∈ J, ContDiff ℝ ∞ (f t))
    (h : ∀ α : JetIndex m, ∃ C : ℝ, ∀ t ∈ J,
      eLpNorm (derivs axis α.val (f t)) 2 volume ≤ ENNReal.ofReal C) : UniformSobolev J m f := by
  letI := FiniteDimensional.complete ℝ V
  choose C hC using h
  refine ⟨∑ α, max (C α) 0,fun t ht => ?_⟩
  have hs (α : JetIndex m) : MemLp (derivs axis α.val (f t)) 2 volume :=
    ⟨(contDiffOn_univ.mp (Mixed.smooth_derivs axis (hf t ht).contDiffOn isOpen_univ
      α.val)).continuous.aestronglyMeasurable,(hC α t ht).trans_lt ENNReal.ofReal_lt_top⟩
  let u : Tuple m (L2Class 3 V) := WithLp.toLp 1 fun α => (hs α).toLp _
  have h₀ : ⇑(u (Connection.Buffer.zero m)) =ᵐ[volume] f t := by
    refine (hs (Connection.Buffer.zero m)).coeFn_toLp.trans (.of_eq ?_)
    exact Mixed.derivs_zero axis (f t)
  have hu : u ∈ Connection.Buffer.H m V := (Connection.Buffer.H.mem_iff u).mpr fun α => by
    have h₁ := (Sobolev.classical_weak (U := ⊤)
      ((hf t ht).of_le (m := m) (mod_cast le_top)).contDiffOn α.val
        (Weighted.mem_indices.mp α.property)).1
    rw [← Mixed.derivs_axis] at h₁
    exact h₁.congr (ae_restrict_of_ae h₀.symm) (ae_restrict_of_ae (hs α).coeFn_toLp.symm)
  refine ⟨⟨u,hu⟩,h₀,?_⟩
  rw [Connection.Buffer.H.norm_eq]
  refine Finset.sum_le_sum fun α _ => ?_
  change ‖(hs α).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    ((hC α t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- The norm on the space is at most the sum of the norms on a set and on its complement. -/
theorem eLpNorm_two_split {E : Type*} [NormedAddCommGroup E] {g : X → E}
    (hg : AEStronglyMeasurable g volume) {S : Set X} (hS : MeasurableSet S) :
    eLpNorm g 2 volume ≤ eLpNorm g 2 (volume.restrict S) + eLpNorm g 2 (volume.restrict Sᶜ) := by
  have he : g = S.indicator g + Sᶜ.indicator g := (indicator_self_add_compl S g).symm
  calc
    eLpNorm g 2 volume = eLpNorm (S.indicator g + Sᶜ.indicator g) 2 volume := by rw [← he]
    _ ≤ eLpNorm (S.indicator g) 2 volume + eLpNorm (Sᶜ.indicator g) 2 volume :=
      eLpNorm_add_le (hg.indicator hS) (hg.indicator hS.compl) one_le_two
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hS,eLpNorm_indicator_eq_eLpNorm_restrict hS.compl]

/-- A jointly smooth field on `[0,a] × ℝ³` whose partial derivatives have bounded `L²` norms on
`{|x| > ρ}` is bounded in `H^m`. -/
theorem uniformSobolev_of_exterior {a ρ : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (Icc 0 a ×ˢ univ))
    (h : ∀ α : JetIndex m, ∃ C : ℝ, ∀ t ∈ Icc 0 a, eLpNorm (derivs axis α.val (f t)) 2
      (volume.restrict {x : X | ρ < ‖x‖}) ≤ ENNReal.ofReal C) : UniformSobolev (Icc 0 a) m f := by
  have hs (t : ℝ) (ht : t ∈ Icc 0 a) : ContDiff ℝ ∞ (f t) := contDiffOn_univ.mp
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨ht,mem_univ x⟩)
  refine uniformSobolev_of_partials hs fun α => ?_
  obtain ⟨C,hC⟩ := h α
  have hc := (Coulomb.Window.spatial_smooth ha hf α.val).continuousOn
  have hk : IsCompact (Icc 0 a ×ˢ closedBall (0:X) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall 0 ρ)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hc.mono (prod_mono_right (subset_univ _)))
  let A := volume (closedBall (0:X) ρ) ^ (2:ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M + ENNReal.ofReal C
  have hA : A < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne)
      ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  refine ⟨A.toReal,fun t ht => ?_⟩
  rw [ENNReal.ofReal_toReal hA.ne]
  have hm : Continuous (derivs axis α.val (f t)) := (contDiffOn_univ.mp
    (Mixed.smooth_derivs axis (hs t ht).contDiffOn isOpen_univ α.val)).continuous
  refine (eLpNorm_two_split hm.aestronglyMeasurable
    (measurableSet_closedBall (x := (0:X)) (ε := ρ))).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_le_of_ae_bound (C := M) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      exact hM (t,x) ⟨ht,hx⟩
    · rw [Measure.restrict_apply_univ]
  · have he : (closedBall (0:X) ρ)ᶜ = {x : X | ρ < ‖x‖} := by
      ext x
      rw [mem_compl_iff,mem_closedBall_zero_iff,not_le]
      rfl
    rw [he]
    exact hC t ht

end Bounds

section Tails

variable {V : Type*} [NormedAddCommGroup V] {J : Set ℝ} {f : ℝ → X → V}

/-- A continuous path of functions vanishing at infinity has uniform tails on a compact set. -/
theorem uniform_tail (hJ : IsCompact J) {G : ℝ → X →ᵇ V} (hG : ContinuousOn G J)
    (he : ∀ t ∈ J, ⇑(G t) = f t) (h₀ : ∀ t ∈ J, Tendsto (f t) (cocompact X) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℝ, ∀ t ∈ J, ∀ x : X, R < ‖x‖ → ‖f t x‖ ≤ ε := by
  refine hJ.induction_on (p := fun S => ∃ R : ℝ, ∀ t ∈ S, ∀ x : X, R < ‖x‖ → ‖f t x‖ ≤ ε)
    ⟨0,fun t ht => ht.elim⟩ ?_ ?_ ?_
  · rintro S T hST ⟨R,hR⟩
    exact ⟨R,fun t ht => hR t (hST ht)⟩
  · rintro S T ⟨R,hR⟩ ⟨Q,hQ⟩
    refine ⟨max R Q,?_⟩
    rintro t (ht|ht) x hx
    · exact hR t ht x ((le_max_left _ _).trans_lt hx)
    · exact hQ t ht x ((le_max_right _ _).trans_lt hx)
  · intro t ht
    have h₁ : ∀ᶠ x in cocompact X, ‖f t x‖ < ε/2 := by
      have h := (h₀ t ht).norm
      rw [norm_zero] at h
      exact h.eventually_lt_const (half_pos hε)
    rw [← cobounded_eq_cocompact,← comap_norm_atTop,eventually_comap] at h₁
    obtain ⟨R,hR⟩ := eventually_atTop.mp h₁
    refine ⟨{s | s ∈ J ∧ dist (G s) (G t) < ε/2},?_,R,fun s hs x hx => ?_⟩
    · exact inter_mem self_mem_nhdsWithin (Metric.tendsto_nhds.mp (hG t ht) _ (half_pos hε))
    · have h₂ : ‖f s x - f t x‖ ≤ dist (G s) (G t) := by
        rw [← he s hs.1,← he t ht,← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist x
      have h₃ := hR ‖x‖ hx.le x rfl
      have h₄ := norm_le_norm_add_norm_sub' (f s x) (f t x)
      linarith [hs.2]

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A path into `H²` with continuous values has uniform tails. -/
theorem sobolev_tail {a b : ℝ} (hab : a < b) {k : ℕ∞} (h : SobolevPath a b k 2 f)
    (hf : ∀ t ∈ Icc a b, Continuous (f t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x : X, R < ‖x‖ → ‖f t x‖ ≤ ε := by
  obtain ⟨F,hF,he⟩ := h
  rw [Connection.Buffer.Path,if_neg hab.ne] at hF
  let T := Coulomb.Window.Inclusions.toC₀ V
  let P := Coulomb.Window.Inclusions.forgetDecay V
  have hv (t : ℝ) (ht : t ∈ Icc a b) : ⇑(T (F t)) = f t :=
    (Continuous.ae_eq_iff_eq volume (T (F t)).continuous (hf t ht)).mp
      ((Coulomb.Window.Inclusions.toC₀_ae (F t)).trans (he t ht))
  refine uniform_tail isCompact_Icc (G := fun t => P (T (F t))) ?_ hv ?_ hε
  · exact (P.continuous.comp T.continuous).comp_continuousOn hF.continuousOn
  · intro t ht
    rw [← hv t ht]
    exact (T (F t)).zero_at_infty'

end Tails

end Curvature.Terminal.Entry
