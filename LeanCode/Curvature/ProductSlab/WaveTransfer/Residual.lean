import Curvature.ProductSlab.CapData.Basic
import Curvature.ProductSlab.Evolution.Operators
import Curvature.Strichartz.FixedFace.Annular

/-!
# The residual on the smooth core and its extension

Step 2 in the proof of Proposition `st:homrestart:wave-transfer:maps`. For smooth spectral pairs f
the classical residual `□Pf` of the half-wave is a class of `L²([0,S];Ḣ¹)` with
`‖d□Pf‖_{L²(dV)} ≤ α‖λf‖₂`. The class is complex linear in the pair, because the wave operator is
linear on distributions. The bounded extension R to X satisfies the same estimate on all of X, since
`‖λk‖₂ = ‖k‖ - η‖dv_k‖_{2,0}` is continuous.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Coarea (scalar_contMDiff)
open Impulse (CapNorm Slab SmoothPair ae_eq_of_stripDist component halfWave halfWave_congr
  halfWave_smooth source_ext spectralCore spectralWeight strip_congr_source wave_integrable)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Graph HomOne)
open Restart.Completed.Annular (waveIntegral)
open Strichartz (boxD)
open Strichartz.FixedFace (WaveData box_wave homNorm_class smoothParts_iff strip_parts window_ae)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Linear

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A map which preserves the combinations `u + c•v` is linear. -/
def combinationMap (T : V → W) (h : ∀ u v (c : ℂ), T (u + c • v) = T u + c • T v) : V →ₗ[ℂ] W :=
  have h₀ : T 0 = 0 := by
    have h₁ := h 0 0 (-1)
    rwa [neg_one_smul,neg_one_smul,neg_zero,add_zero,add_neg_cancel] at h₁
  { toFun := T
    map_add' := fun u v => by
      have h₁ := h u v 1
      rwa [one_smul,one_smul] at h₁
    map_smul' := fun c u => by
      have h₁ := h 0 u c
      rwa [zero_add,h₀,zero_add] at h₁ }

/-- A seminorm which is bounded by the norm is continuous. -/
theorem capNorm_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : Seminorm ℂ E}
    {M : ℝ} (hM : 1 ≤ M) (hp : CapNorm p M) : Continuous p :=
  (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun x y => by
    rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (zero_le_one.trans hM)]
    exact (abs_sub_map_le_sub p x y).trans (hp _).2).continuous

end Linear

section HalfWave

variable {f f' : Space → ℂ × ℂ} (hf : SmoothPair f) (hf' : SmoothPair f') (c : ℂ)

theorem component_combine (z w : ℂ × ℂ) (ε : Sign) :
    component (z + c • w) ε = component z ε + c * component w ε := by
  unfold component
  split_ifs <;> rfl

include hf hf'

/-- Smooth pairs form a complex linear space. -/
theorem smoothPair_combine : SmoothPair fun ξ => f ξ + c • f' ξ where
  smooth := hf.smooth.add (hf'.smooth.const_smul c)
  compact := hf.compact.add (hf'.compact.comp_left (g := fun z : ℂ × ℂ => c • z) (smul_zero c))
  away h := by
    have h₁ := closure_mono ((Function.support_add f fun ξ => c • f' ξ).trans
      (union_subset_union_right _ (Function.support_const_smul_subset c f'))) h
    rw [closure_union] at h₁
    exact h₁.elim hf.away hf'.away

/-- The half-wave is complex linear on smooth pairs. -/
theorem halfWave_combine {S Λ : ℝ} (G : Slab S Λ) {p : Point 3} (hp : p ∈ strip 0 S) :
    halfWave G.u (fun ξ => f ξ + c • f' ξ) p = halfWave G.u f p + c * halfWave G.u f' p := by
  have hv (ε : Sign) : Continuous fun θ : Sphere => G.u ε θ p := by
    have hc : Continuous fun θ : Sphere =>
        (((⟨p.1,hp.1⟩,p.2) : Time.Domain.closedInterval G.lt × Space),θ) :=
      continuous_const.prodMk continuous_id
    exact (scalar_contMDiff (G.smooth_u ε)).continuous.comp hc
  have h₁ (ε : Sign) := wave_integrable (hv ε) (hf.annular ε).integrable
  have h₂ (ε : Sign) := (wave_integrable (hv ε) (hf'.annular ε).integrable).const_mul c
  rw [halfWave,halfWave,halfWave,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [waveIntegral,waveIntegral,waveIntegral,← integral_const_mul]
  refine Eq.trans ?_ (integral_add (h₁ ε) (h₂ ε))
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [component_combine]
  split_ifs <;> ring

end HalfWave

section Classical

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {U U' U'' : ℝ × Space → ℂ}

/-- A smooth function solves the weak equation with its classical velocity and source. -/
theorem smooth_waveEquation (hU : ContDiffOn ℝ ∞ U (strip a b)) :
    WaveEquation N (fun t x => U (t,x)) (fun t x => N.vel U (t,x)) fun t x => N.wave U (t,x) :=
  ⟨(smooth_waveCurve N hU).1.time,(smooth_waveCurve N hU).2⟩

/-- The class F of `L²(I;Ḣ¹)` is the classical residual `□U` in the `L⁶(dx)` realization of almost
every slice. -/
def ResidualClass (U : ℝ × Space → ℂ) (F : HomForcing a b) : Prop :=
  ∀ᵐ t ∂stripTime a b, ((F t).value : Space → ℂ) =ᵐ[volume] fun x => N.wave U (t,x)

namespace ResidualClass

variable {N} {F F' : HomForcing a b}

theorem unique (h : ResidualClass N U F) (h' : ResidualClass N U F') : F = F' :=
  source_ext (strip_congr_source (hom_source F) (by
    filter_upwards [h,h'] with t h₁ h₂ using h₁.trans h₂.symm))

theorem equation (hU : ContDiffOn ℝ ∞ U (strip a b)) (h : ResidualClass N U F) :
    WaveEquation N (fun t x => U (t,x)) (fun t x => N.vel U (t,x)) fun t => (F t).value :=
  ⟨(smooth_waveEquation N hU).time,
    (smooth_waveEquation N hU).box.trans (strip_congr_source (hom_source F) h).symm⟩

/-- The residual is complex linear, because the wave operator on distributions is linear. -/
theorem combine (hU : ContDiffOn ℝ ∞ U (strip a b)) (hU' : ContDiffOn ℝ ∞ U' (strip a b))
    (hU'' : ContDiffOn ℝ ∞ U'' (strip a b)) (h : ResidualClass N U F)
    (h' : ResidualClass N U' F') (c : ℂ) (he : ∀ p ∈ strip a b, U'' p = U p + c * U' p) :
    ResidualClass N U'' (F + c • F') := by
  have hl {U : ℝ × Space → ℂ} (hU : ContDiffOn ℝ ∞ U (strip a b)) :
      LocalCurve a b fun t x => U (t,x) := LocalCurve.of_continuous hU.continuousOn
  have hw {U : ℝ × Space → ℂ} (hU : ContDiffOn ℝ ∞ U (strip a b)) :
      LocalCurve a b fun t x => N.vel U (t,x) := (smooth_waveCurve N hU).1.velocity
  have H : WaveEquation N (fun t x => U (t,x) + c * U' (t,x))
      (fun t x => N.vel U (t,x) + c * N.vel U' (t,x)) fun t => ((F + c • F') t).value := by
    refine (h.equation hU).combine (h'.equation hU') c (hl hU) (hl hU') (hw hU) (hw hU')
      (hom_source F) (hom_source F') (fun t => .of_eq rfl) (fun t => .of_eq rfl) ?_
    filter_upwards [Lp.coeFn_add F (c • F'),Lp.coeFn_smul c F'] with t h₁ h₂
    rw [h₁,Pi.add_apply,h₂]
    exact class_combine _ _ c
  have h₁ : stripDist a b (fun t x => U'' (t,x)) =
      stripDist a b fun t x => U (t,x) + c * U' (t,x) :=
    strip_congr (hl hU'') fun t ht => .of_forall fun x => he (t,x) ⟨ht,mem_univ _⟩
  have h₂ := H.box
  rw [← h₁,(smooth_waveEquation N hU'').box] at h₂
  exact (ae_eq_of_stripDist (hl (N.strip_wave_smooth hU'')).source (hom_source _) h₂).mono
    fun t ht => ht.symm

end ResidualClass
end Classical

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ} {h : WaveData D Λ K ε M η} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

include h in
/-- The half-wave of a smooth pair on the product of the fixed-face data is smooth. -/
theorem halfWave_contDiffOn {f : Space → ℂ × ℂ} (hf : SmoothPair f) :
    ContDiffOn ℝ ∞ (halfWave D.phaseAt f) (strip 0 S) := halfWave_smooth (shortChart h).slab hf

namespace CoreData

variable (P : CoreData h X) {k k' : X} {f f' : Space → ℂ × ℂ}

theorem spectral_combine (he : P.spectral k =ᵐ[volume] f) (he' : P.spectral k' =ᵐ[volume] f')
    (c : ℂ) : P.spectral (k + c • k') =ᵐ[volume] fun ξ => f ξ + c • f' ξ := by
  rw [map_add,map_smul]
  filter_upwards [AEEqFun.coeFn_add (P.spectral k) (c • P.spectral k'),
    AEEqFun.coeFn_smul c (P.spectral k'),he,he'] with ξ h₁ h₂ h₃ h₄
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄]

theorem weight_top (k : X) : spectralWeight (P.spectral k) ≠ ⊤ :=
  ((P.dominated k).trans_lt ENNReal.ofReal_lt_top).ne

theorem weight_le_norm (k : X) : (spectralWeight (P.spectral k)).toReal ≤ ‖k‖ :=
  ENNReal.toReal_le_of_le_ofReal (norm_nonneg k) (P.dominated k)

/-- The function `‖λk‖₂ = ‖k‖ - η‖dv_k‖_{2,0}` is continuous on X. -/
theorem weight_continuous : Continuous fun k => (spectralWeight (P.spectral k)).toReal := by
  have hG : Restart.Completed.SliceMetric (D.leaf 0) Λ _ :=
    h.chart.sliceMetric (left_mem_Icc.mpr D.full.lt.le)
  have hz : Continuous fun k => (Restart.Completed.sizeZ (D.leaf 0)
      (Graph.position (P.A₀ k))).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous ((slice_sizeZ_continuous hG).comp
      (Graph.position.continuous.comp P.A₀.continuous)) fun k => slice_sizeZ_top hG _
  refine (continuous_norm.sub (hz.const_mul η)).congr fun k => ?_
  have e := congrArg ENNReal.toReal (P.norm_eq k)
  rw [ENNReal.toReal_ofReal (norm_nonneg k),ENNReal.toReal_add (P.weight_top k)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (slice_sizeZ_top hG _)),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h.weight_pos.le] at e
  rw [Pi.sub_apply,e]
  exact add_sub_cancel_right _ _

/-- The classical residual of a core pair as a class of `L²([0,S];Ḣ¹)` with the bound α. -/
theorem exists_residual (hf : SmoothPair f) (he : P.spectral k =ᵐ[volume] f) :
    ∃ F : HomForcing 0 S, ResidualClass h.chart.cut.whole (halfWave D.phaseAt f) F ∧
      D.homNorm D.full F ≤ ENNReal.ofReal P.α * spectralWeight (P.spectral k) := by
  have hU := halfWave_contDiffOn (h := h) hf
  have hg := h.chart.cut.wave_smooth hU
  obtain ⟨m,b⟩ := P.residual k f hf he
  have hb : boxD (D.setting D.full) (halfWave D.phaseAt f ∘ incl) =
      h.chart.cut.normal.wave (halfWave D.phaseAt f) ∘ incl := funext (box_wave hU h.chart.cut)
  rw [hb] at m b
  obtain ⟨F,hF⟩ := Strichartz.FixedFace.hom_path h.chart.cut (smoothParts_iff.mp (strip_parts hg))
    (b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (P.weight_top k).lt_top)) (.inl m)
  exact ⟨F,window_ae (W := D.full) (p := fun t => ((F t).value : Space → ℂ) =ᵐ[volume]
      fun x => h.chart.cut.normal.wave (halfWave D.phaseAt f) (t,x)) (hF.mono fun t ht => ht.1),
    (homNorm_class hg (hF.mono fun t ht => ht.1)).trans_le b⟩

/-- The smooth core as a complex linear subspace of X. -/
def core : Submodule ℂ X :=
  combinationSpace (spectralCore P.spectral) P.core_dense.nonempty (by
    rintro k ⟨f,hf,he⟩ k' ⟨f',hf',he'⟩ c
    exact ⟨_,smoothPair_combine hf hf' c,P.spectral_combine he he' c⟩)

theorem core_rep (u : P.core) : ∃ f, SmoothPair f ∧ P.spectral u =ᵐ[volume] f := u.2

theorem core_mk (hf : SmoothPair f) (he : P.spectral k =ᵐ[volume] f) : k ∈ P.core := ⟨f,hf,he⟩

theorem core_range : DenseRange P.core.subtype := by
  rw [DenseRange,Submodule.coe_subtype,Subtype.range_coe]
  exact P.core_dense

theorem exists_core_residual (u : P.core) : ∃ F : HomForcing 0 S,
    (∀ f, SmoothPair f → P.spectral u =ᵐ[volume] f →
      ResidualClass h.chart.cut.whole (halfWave D.phaseAt f) F) ∧
    D.homNorm D.full F ≤ ENNReal.ofReal P.α * spectralWeight (P.spectral u) := by
  obtain ⟨f,hf,he⟩ := P.core_rep u
  obtain ⟨F,hF,hb⟩ := P.exists_residual hf he
  exact ⟨F,fun f' _ he' => halfWave_congr (he.symm.trans he') D.phaseAt ▸ hF,hb⟩

/-- The class of the residual of a core element. -/
def residualOf (u : P.core) : HomForcing 0 S := (P.exists_core_residual u).choose

theorem residualOf_class (u : P.core) (hf : SmoothPair f) (he : P.spectral u =ᵐ[volume] f) :
    ResidualClass h.chart.cut.whole (halfWave D.phaseAt f) (P.residualOf u) :=
  (P.exists_core_residual u).choose_spec.1 f hf he

theorem residualOf_le (u : P.core) : h.chart.srcNorm (P.residualOf u) ≤
    P.α * (spectralWeight (P.spectral u)).toReal := by
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.weight_top _))
    (P.exists_core_residual u).choose_spec.2).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal P.α_nonneg]

/-- The residual as a complex linear map on the core. -/
def coreResidual : P.core →ₗ[ℂ] HomForcing 0 S :=
  combinationMap P.residualOf fun u v c => by
    obtain ⟨f,hf,he⟩ := P.core_rep u
    obtain ⟨f',hf',he'⟩ := P.core_rep v
    have hg := smoothPair_combine hf hf' c
    exact (P.residualOf_class (u + c • v) hg (P.spectral_combine he he' c)).unique
      ((P.residualOf_class u hf he).combine (halfWave_contDiffOn (h := h) hf)
        (halfWave_contDiffOn (h := h) hf') (halfWave_contDiffOn (h := h) hg)
        (P.residualOf_class v hf' he') c
          fun p hp => halfWave_combine hf hf' c (shortChart h).slab hp)

theorem coreResidual_norm (u : P.core) :
    ‖P.coreResidual u‖ ≤ √2 * Λ ^ (5/4:ℝ) * P.α * ‖P.core.subtype u‖ := by
  obtain ⟨h₁,h₂⟩ := h.chart.srcNorm_equiv
  rw [mul_assoc]
  refine (h₂.norm_le h₁ _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h₁))
  exact (P.residualOf_le u).trans (mul_le_mul_of_nonneg_left (P.weight_le_norm _) P.α_nonneg)

/-- The bounded extension `Rk = □Pk` of the residual to X. -/
def R : X →L[ℂ] HomForcing 0 S := P.coreResidual.extendOfNorm P.core.subtype

theorem R_apply (u : P.core) : P.R u = P.residualOf u :=
  LinearMap.extendOfNorm_eq P.core_range ⟨_,P.coreResidual_norm⟩ u

/-- On the core the class Rk is the classical residual of the half-wave. -/
theorem R_core (hf : SmoothPair f) (he : P.spectral k =ᵐ[volume] f) :
    ResidualClass h.chart.cut.whole (halfWave D.phaseAt f) (P.R k) := by
  have h₁ := P.residualOf_class ⟨k,P.core_mk hf he⟩ hf he
  rwa [← P.R_apply] at h₁

/-- The bound `‖dRk‖_{L²(dV)} ≤ α‖λk‖₂` for every k in X. -/
theorem R_le (k : X) :
    h.chart.srcNorm (P.R k) ≤ P.α * (spectralWeight (P.spectral k)).toReal := by
  obtain ⟨h₁,h₂⟩ := h.chart.srcNorm_equiv
  refine P.core_range.induction_on (p := fun k => h.chart.srcNorm (P.R k) ≤
    P.α * (spectralWeight (P.spectral k)).toReal) k
      (isClosed_le ((capNorm_continuous h₁ h₂).comp P.R.continuous)
        (P.weight_continuous.const_mul _)) fun u => ?_
  rw [Submodule.coe_subtype,P.R_apply]
  exact P.residualOf_le u

theorem R_homNorm (k : X) : D.homNorm D.full (P.R k) ≤
    ENNReal.ofReal P.α * spectralWeight (P.spectral k) := by
  have h₁ := ENNReal.ofReal_le_ofReal (P.R_le k)
  rwa [h.chart.srcNorm_eq,ENNReal.ofReal_mul P.α_nonneg,ENNReal.ofReal_toReal (P.weight_top k)]
    at h₁

end CoreData
end Curvature.ProductSlab
