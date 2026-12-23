import Curvature.ProductSlab.Impulse.Cylinder
import Curvature.ProductSlab.Impulse.TimeWeights

/-!
# Integrated impulses

Lemma `st:fd161-1:impulse-tests`. The pairing with a test is a bounded functional on `L²(I;L²(Q))`,
so it commutes with the integral over the births. The identities of a single path on the times after
its birth s have the cap values at s as boundary terms. For the cap pair `(0,-n(s)F(s))` these are 0
and `∫ψ(s)F(s)`, and integration in s gives `TJ = W` and `□J = F + K₀`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Fourier
open Restart.Completed (HomOne Graph IsHessian mulTest mulTest_apply)
open Wave.Normal

section Pairing

variable {S L : ℝ} {k : ℝ × Space → ℝ}

theorem weight_mem (hk : Continuous k) (S L : ℝ) : MemLp (fun z => (k z : ℂ)) 2
    ((stripTime 0 S).prod ((volume : Measure Space).restrict (cube L))) := by
  rw [← cylinder_measure]
  obtain ⟨C,hC⟩ := (cylinder_compact S L).exists_bound_of_continuousOn hk.continuousOn
  refine .of_bound (Complex.continuous_ofReal.comp hk).aestronglyMeasurable C ?_
  refine ae_restrict_of_forall_mem (cylinder_measurable S L) fun z hz => ?_
  rw [Complex.norm_real]
  exact hC z hz

/-- The functional `g ↦ ∫∫kg` on `L²(I;L²(Q))` for a continuous weight k. -/
def pairing (hk : Continuous k) (S L : ℝ) :
    Lp (Lp ℂ 2 ((volume : Measure Space).restrict (cube L))) 2 (stripTime 0 S) →L[ℂ] ℂ :=
  innerSL ℂ (ProductL2.toSlices ((weight_mem hk S L).toLp _))

theorem pairing_level (hk : Continuous k) (hz : ∀ t x, x ∉ cube L → k (t,x) = 0)
    {g : Lp (Lp ℂ 2 ((volume : Measure Space).restrict (cube L))) 2 (stripTime 0 S)}
    {u : ℝ → Space → ℂ}
    (hu : ∀ᵐ t ∂stripTime 0 S, (g t : Space → ℂ) =ᵐ[volume.restrict (cube L)] u t) :
    pairing hk S L g = ∫ t, level k u t ∂stripTime 0 S := by
  have hr := ProductL2.represents ((weight_mem hk S L).toLp _)
  have hw := Measure.ae_ae_of_ae_prod (weight_mem hk S L).coeFn_toLp
  rw [pairing,innerSL_apply_apply,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hr,hw] with t h₁ h₂ h₃
  have hx : ∀ x, x ∉ cube L → k (t,x) • u t x = 0 := fun x hx => by rw [hz t x hx,zero_smul]
  rw [L2.inner_def,level,← setIntegral_eq_integral_of_forall_compl_eq_zero hx]
  refine integral_congr_ae ?_
  filter_upwards [h₁,h₂,h₃] with x k₁ k₂ k₃
  rw [k₁,← k₂,k₃,RCLike.inner_apply,Complex.conj_ofReal,Complex.real_smul,mul_comm]

theorem level_mask (k : ℝ × Space → ℝ) (u : ℝ → Space → ℂ) (s t : ℝ) :
    level k (fun t x => mask ℂ s t • u t x) t = mask ℂ s t • level k u t := by
  rw [level,level,← integral_smul]
  exact integral_congr_ae (.of_forall fun x => smul_comm _ _ _)

/-- Tests vanish outside a cube, at all times. -/
theorem test_cube (ψ : 𝓓(openStrip 0 S, ℝ)) : ∃ L, ∀ t x, x ∉ cube L → ψ (t,x) = 0 := by
  obtain ⟨r,hr⟩ :=
    (ψ.hasCompactSupport.isCompact.image continuous_snd).isBounded.subset_closedBall 0
  refine ⟨r,fun t x hx => image_eq_zero_of_notMem_tsupport fun h => hx fun i => ?_⟩
  have h₁ := mem_closedBall_zero_iff.mp (hr ⟨_,h,rfl⟩)
  exact (Real.norm_eq_abs (x i)).symm.le.trans ((PiLp.norm_apply_le x i).trans h₁)

variable {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : Icc 0 S → X →L[ℂ] Graph η} {C : ℝ} (hA : Orbits A C) (hS : 0 < S) {h : ℝ → X}
    (hh : Integrable h (stripTime 0 S)) (ψ : 𝓓(openStrip 0 S, ℝ))

include hA hh in
/-- The pairing of a field of the integrated path is the integral of the cut pairings. -/
theorem cut_field (V : PathField) :
    Integrable (fun s => ∫ t, mask ℂ s t • level ψ (fun t => V.value (A (clamp hS t) (h s))) t
      ∂stripTime 0 S) (stripTime 0 S) ∧
    ∫ t, level ψ (fun t => V.value (cutPath A h (clamp hS t))) t ∂stripTime 0 S =
      ∫ s, (∫ t, mask ℂ s t • level ψ (fun t => V.value (A (clamp hS t) (h s))) t
        ∂stripTime 0 S) ∂stripTime 0 S := by
  obtain ⟨L,hL⟩ := test_cube ψ
  have hi := masked_integrable hA hh (sliceField L V) hS
  have h₁ (z : C(Icc 0 S, Graph η)) : pairing ψ.continuous S L (traceL hS (sliceField L V) z) =
      ∫ t, level ψ (fun t => V.value (z (clamp hS t))) t ∂stripTime 0 S := by
    refine pairing_level ψ.continuous hL ?_
    filter_upwards [traceL_ae hS (sliceField L V) z] with t ht
    rw [ht]
    exact sliceField_ae L V _
  have h₂ (s : ℝ) : pairing ψ.continuous S L (masked ℂ id s (traceL hS (sliceField L V)
      (hA.orbit hS (h s)))) = ∫ t, mask ℂ s t • level ψ (fun t => V.value (A (clamp hS t) (h s))) t
        ∂stripTime 0 S := by
    refine (pairing_level ψ.continuous hL
      (u := fun t x => mask ℂ s t • V.value (A (clamp hS t) (h s)) x) ?_).trans
        (integral_congr_ae (.of_forall fun t => level_mask _ _ s t))
    filter_upwards [traceL_ae hS (sliceField L V) (hA.orbit hS (h s)),masked_ae (𝕜 := ℂ)
      measurable_id s (traceL hS (sliceField L V) (hA.orbit hS (h s)))] with t ht hm
    rw [hm,ht]
    filter_upwards [Lp.coeFn_smul (mask ℂ s t) (sliceField L V (hA.orbit hS (h s) (clamp hS t))),
      sliceField_ae L V (hA.orbit hS (h s) (clamp hS t))] with x k₁ k₂
    exact k₁.trans (congrArg (mask ℂ s t • ·) k₂)
  constructor
  · exact ((pairing ψ.continuous S L).integrable_comp hi).congr (.of_forall h₂)
  · refine (h₁ (cutPath A h)).symm.trans ((congrArg (pairing ψ.continuous S L)
      (cutPath_projection hA hh (sliceField L V) hS)).trans ?_)
    refine ((pairing ψ.continuous S L).integral_comp_comm hi).symm.trans ?_
    exact integral_congr_ae (.of_forall h₂)

omit [NormedSpace ℂ X] in
/-- The same for sources. -/
theorem cut_source {f : ℝ → HomForcing 0 S}
    (hf : Integrable (fun s => masked ℂ id s (f s)) (stripTime 0 S)) :
    Integrable (fun s => ∫ t, mask ℂ s t • level ψ (fun t => (f s t).value) t
      ∂stripTime 0 S) (stripTime 0 S) ∧
    ∫ t, level ψ (fun t => ((∫ s, masked ℂ id s (f s) ∂stripTime 0 S : HomForcing 0 S) t).value) t
        ∂stripTime 0 S = ∫ s, (∫ t, mask ℂ s t • level ψ (fun t => (f s t).value) t
          ∂stripTime 0 S) ∂stripTime 0 S := by
  obtain ⟨L,hL⟩ := test_cube ψ
  let T : HomForcing 0 S →L[ℂ] ℂ :=
    (pairing ψ.continuous S L).comp ((homLocal (cube L)).compLpL 2 (stripTime 0 S))
  have h₁ (F : HomForcing 0 S) : T F = ∫ t, level ψ (fun t => (F t).value) t ∂stripTime 0 S := by
    refine pairing_level ψ.continuous hL ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (homLocal (cube L)) F] with t ht
    exact (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 ((volume : Measure Space).restrict
      (cube L)) => (u : Space → ℂ)) ht)).trans (homLocal_ae _)
  have h₂ (s : ℝ) : T (masked ℂ id s (f s)) = ∫ t, mask ℂ s t • level ψ (fun t => (f s t).value) t
      ∂stripTime 0 S := by
    rw [h₁]
    refine integral_congr_ae ?_
    filter_upwards [masked_ae (𝕜 := ℂ) measurable_id s (f s)] with t ht
    rw [← level_mask,level,level]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (mask ℂ s t) (f s t).value] with x hx
    refine congrArg (ψ (t,x) • ·) ?_
    rw [ht]
    exact hx
  constructor
  · exact (T.integrable_comp hf).congr (.of_forall h₂)
  · rw [← h₁,← T.integral_comp_comm hf]
    exact integral_congr_ae (.of_forall h₂)

end Pairing

section Births

variable {S : ℝ} {u v : ℝ → Space → ℂ}

theorem level_congr (k : ℝ × Space → ℝ) {t : ℝ} (h : u t =ᵐ[volume] v t) :
    level k u t = level k v t :=
  integral_congr_ae (by filter_upwards [h] with x hx; exact congrArg (k (t,x) • ·) hx)

theorem mask_integrable {f : ℝ → ℂ} (hf : Integrable f (stripTime 0 S)) (s : ℝ) :
    Integrable (fun t => mask ℂ s t • f t) (stripTime 0 S) :=
  hf.bdd_smul 1 ((mask_joint (𝕜 := ℂ)).comp (measurable_const.prodMk
    measurable_id)).aestronglyMeasurable (.of_forall fun t => mask_norm s t)

/-- Cuts of source curves. -/
theorem source_mask (hu : SourceCurve 0 S u) (s : ℝ) :
    SourceCurve 0 S fun t x => mask ℂ s t • u t x := by
  obtain ⟨f,hf⟩ := hu.joint
  refine ⟨⟨fun z => mask ℂ s z.1 • f z,((mask_joint (𝕜 := ℂ)).comp
    (measurable_const.prodMk measurable_fst)).smul hf.measurable,?_⟩,fun r => ?_⟩
  · filter_upwards [hf.slices] with t ht
    filter_upwards [ht] with x hx
    exact congrArg (mask ℂ s t • ·) hx
  · refine (lintegral_mono fun t => eLpNorm_mono fun x => ?_).trans_lt (hu.finite r)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mask_norm s t)

theorem hom_value_zero : ((0 : HomOne).value : Space → ℂ) =ᵐ[volume] 0 := by
  have h : (0 : HomOne).value = 0 :=
    (Restart.Completed.valueL_apply 0).symm.trans (map_zero Restart.Completed.valueL)
  rw [h]
  exact Lp.coeFn_zero _ _ _

theorem hom_value_neg (w : HomOne) : ((-w).value : Space → ℂ) =ᵐ[volume] -w.value := by
  have h : (-w).value = -w.value := by
    rw [← Restart.Completed.valueL_apply,map_neg,Restart.Completed.valueL_apply]
  rw [h]
  exact Lp.coeFn_neg _

/-- The pair `(0,w)` in the graph space. -/
def velocityPair (η : Ioc (0:ℝ) 1) : HomOne →ₗᵢ[ℂ] Graph η where
  toFun w := Graph.mk 0 w 0 .zero
  map_add' w w' := Graph.ext
    (by rw [map_add,Graph.position_mk,Graph.position_mk,Graph.position_mk,add_zero])
    (by rw [map_add,Graph.velocity_mk,Graph.velocity_mk,Graph.velocity_mk])
  map_smul' c w := Graph.ext
    (by rw [RingHom.id_apply,map_smul,Graph.position_mk,Graph.position_mk,smul_zero])
    (by rw [RingHom.id_apply,map_smul,Graph.velocity_mk,Graph.velocity_mk])
  norm_map' w := by
    change ‖(Graph.mk 0 w 0 .zero : Graph η)‖ = _
    have h : ‖(0 : HomOne).gradient‖ = 0 := norm_zero (E := HomOne)
    have h' : ‖w.gradient‖ = ‖w‖ := rfl
    rw [Graph.norm_eq,Graph.hessian_mk,Graph.velocity_mk,Graph.position_mk,h,h',norm_zero,mul_zero,
      add_zero,zero_add]

theorem velocityPair_position {η : Ioc (0:ℝ) 1} (w : HomOne) :
    Graph.position (velocityPair η w) = 0 := Graph.position_mk 0 w 0 .zero

theorem velocityPair_velocity {η : Ioc (0:ℝ) 1} (w : HomOne) :
    Graph.velocity (velocityPair η w) = w := Graph.velocity_mk 0 w 0 .zero

end Births

namespace Data

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Data G η X)

/-- The integral `K₀ = ∫χ_sRh(s)ds` of the cut residuals. -/
def residualIntegral (h : ℝ → X) : HomForcing 0 S :=
  ∫ s, masked ℂ id s (D.R (h s)) ∂stripTime 0 S

/-- The integral exists, with the bound from the equivalent source norm. -/
theorem residual_integral {h : ℝ → X} (hh : Integrable h (stripTime 0 S)) :
    Integrable (fun s => masked ℂ id s (D.R (h s))) (stripTime 0 S) ∧
      D.src (D.residualIntegral h) ≤ D.C_R * η * ∫ s, ‖h s‖ ∂stripTime 0 S :=
  cut_integral (I := univ) measurable_id time_level D.src D.src_norm (fun s _ => D.src_cut s) D.R
    D.source_bound measurable_id (.of_forall fun _ => mem_univ _) hh

section Birth

variable (x : X) {s : ℝ} (hs : s ∈ Icc 0 S) (ψ : 𝓓(openStrip 0 S, ℝ))
include hs

/-- The position identity on the times after the birth s, with the actual cap value. -/
theorem birth_time : ∫ t, mask ℂ s t • (level (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ))
      (graphPosition G.lt.le (D.path x)) t +
        level ψ (fun t y => G.n (t,y) • graphVelocity G.lt.le (D.path x) t y) t) ∂stripTime 0 S =
    -level ψ (graphPosition G.lt.le (D.path x)) s :=
  cut_time (D.waveEquation x) (position_curve G.lt.le (D.path x))
    (velocity_curve G.lt.le (D.path x)) ψ hs

/-- If the position vanishes at the birth, the cut path satisfies the position equation. -/
theorem birth_time_zero (hp : Graph.position (D.A (clamp G.lt s) x) = 0) :
    ∫ t, mask ℂ s t • (level (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ))
      (graphPosition G.lt.le (D.path x)) t +
        level ψ (fun t y => G.n (t,y) • graphVelocity G.lt.le (D.path x) t y) t) ∂stripTime 0 S =
      0 := by
  have h : graphPosition G.lt.le (D.path x) s =ᵐ[volume] 0 :=
    (EventuallyEq.of_eq (congrArg (fun w : HomOne => (w.value : Space → ℂ)) hp)).trans
      hom_value_zero
  rw [D.birth_time x hs ψ,level_congr (v := fun _ => 0) ψ h,level]
  simp

/-- With the cap pair `(0,-n(s)w)` the wave identity after the birth has the right side `∫ψ(s)w`. -/
theorem birth_box {w : HomOne} (hc : D.A (clamp G.lt s) x =
      velocityPair η (-(multiply ℂ ℂ (fun y => G.n (s,y)) w))) :
    let χ := mulTest (G.metricOn strip_sub).smooth_inv_density ψ
    ∫ t, mask ℂ s t • (level (G.flowTest strip_sub χ) (graphPosition G.lt.le (D.path x)) t -
      level ψ (fun t => (D.R x t).value) t) ∂stripTime 0 S = ∫ y, ψ (s,y) • w.value y := by
  intro χ
  have hp : graphPosition G.lt.le (D.path x) s =ᵐ[volume] 0 := by
    have h := (congrArg Graph.position hc).trans (velocityPair_position _)
    exact (EventuallyEq.of_eq (congrArg (fun w : HomOne => (w.value : Space → ℂ)) h)).trans
      hom_value_zero
  have hv : graphVelocity G.lt.le (D.path x) s =ᵐ[volume] fun y => -(G.n (s,y) • w.value y) := by
    have h := (congrArg Graph.velocity hc).trans (velocityPair_velocity _)
    refine (EventuallyEq.of_eq (congrArg (fun w : HomOne => (w.value : Space → ℂ)) h)).trans ?_
    filter_upwards [hom_value_neg (multiply ℂ ℂ (fun y => G.n (s,y)) w),
      multiply_value (G.lapse_mul.multiplier hs) w] with y h₁ h₂
    rw [h₁,Pi.neg_apply,h₂]
  refine (cut_box (D.waveEquation x) (position_curve G.lt.le (D.path x))
    (velocity_curve G.lt.le (D.path x)) ψ hs (hom_source (D.source x))).trans ?_
  have h₀ : level (mulTest (G.smooth_μ' strip_sub) (∂_{direction (d := 3) 0} χ :
      𝓓(openStrip 0 S, ℝ))) (graphPosition G.lt.le (D.path x)) s = 0 := by
    rw [level_congr (v := fun _ => 0) _ hp,level]
    simp
  rw [h₀,sub_zero,level,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hv] with y hy
  have hn := (G.n_pos (p := (s,y)) ⟨hs,mem_univ _⟩).ne'
  have hρ := (G.ρ_pos (p := (s,y)) ⟨hs,mem_univ _⟩).ne'
  have hd := G.metric_density (p := (s,y)) ⟨hs,mem_univ _⟩
  have hm : mulTest (G.smooth_μ' strip_sub) χ (s,y) * G.n (s,y) * G.n (s,y) = ψ (s,y) := by
    rw [mulTest_apply,mulTest_apply,hd,NormalMetric.μ]
    field_simp
  rw [hy,smul_neg,smul_neg,neg_neg,smul_smul,smul_smul,hm]

end Birth

end Data

end Curvature.ProductSlab.Impulse
