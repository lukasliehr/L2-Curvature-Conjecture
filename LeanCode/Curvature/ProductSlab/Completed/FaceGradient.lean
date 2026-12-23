import Curvature.ProductSlab.Completed.FaceTrace

/-!
# Weak derivative pairs on the faces

For `st:fd160-1:face-limit`, step 3. A pair (U,V) of `L²_loc(dν_H)` with U tangent to the sections
is the weak pair `(∇_Pu,ℓu)` if `∫ Yu dν_H = -∫ u div Y dν_H` for all smooth tangent fields Y with
compact support in the interior of the face, where `Yu = ∑ Y_k(U_k + N_kV)`. This holds for the
classical derivatives of functions which are smooth in the open strip, passes to limits in
`L²_loc(dν_H)`, and determines the pair almost everywhere.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Wave (Point dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S}

theorem open_partials {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (openStrip W.a W.b)) :
    ContinuousOn (timeD W.a W.b f) (openStrip W.a W.b) ∧
      ∀ k, ContinuousOn (D.frameD k f) (openStrip W.a W.b) := by
  have hf₁ : ContDiffOn ℝ 1 f (openStrip W.a W.b) := hf.of_le (by simp)
  have hd {z} (hz : z ∈ openStrip W.a W.b) : DifferentiableAt ℝ f z :=
    Face.open_differentiable hf₁ hz
  refine ⟨(Face.open_deriv hf₁ (direction (d := 3) 0)).congr fun z hz =>
    interior_timeD open_strip hz (hd hz),fun k => continuousOn_finsetSum _ fun a _ => ?_⟩
  exact ((D.leg_component W k a).continuousOn.mono openStrip_subset).smul
    ((Face.open_deriv hf₁ (direction (d := 3) a.succ)).congr fun z hz =>
      interior_dx open_strip hz (hd hz) a)

namespace Face

variable (H : Face D W)

theorem open_pair {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (openStrip W.a W.b)) :
    (∀ k, ContinuousOn (H.gradOf f k) (incl ⁻¹' openStrip W.a W.b)) ∧
      ContinuousOn (H.rayOf f) (incl ⁻¹' openStrip W.a W.b) := by
  have h := open_partials (D := D) hf
  have hm : MapsTo (incl : W.J × Space → ℝ × Space) (incl ⁻¹' openStrip W.a W.b)
    (openStrip W.a W.b) := fun _ hq => hq
  have hi := (incl_continuous (J := W.J)).continuousOn (s := incl ⁻¹' openStrip W.a W.b)
  have h₁ (k) := (h.2 k).comp hi hm
  have hs : ContinuousOn (fun q => ∑ i, H.normalComp i q • D.frameD i f (incl q))
      (incl ⁻¹' openStrip W.a W.b) :=
    continuousOn_finsetSum _ fun i _ => (H.normalComp_continuous i).continuousOn.smul (h₁ i)
  have hn : ContinuousOn (fun q : W.J × Space => (D.lapseAt (incl q))⁻¹)
      (incl ⁻¹' openStrip W.a W.b) := by
    exact ((D.n_continuous W).inv₀ fun q => (D.n_pos W q).ne').continuousOn.congr
      fun q _ => congrArg Inv.inv (D.lapseAt_eq W q)
  have ht : ContinuousOn (fun q : W.J × Space => (D.lapseAt (incl q))⁻¹ •
      timeD W.a W.b f (incl q)) (incl ⁻¹' openStrip W.a W.b) := hn.smul (h.1.comp hi hm)
  exact ⟨fun k => (h₁ k).sub ((H.normalComp_continuous k).continuousOn.smul hs),ht.add hs⟩

/-- The restrictions of a function which is smooth in the open strip and of its derivative pair are
locally square integrable. -/
theorem open_locals {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (openStrip W.a W.b)) :
    H.LocalSquare (fun q => f (incl q)) ∧ (∀ k, H.LocalSquare (H.gradOf f k)) ∧
      H.LocalSquare (H.rayOf f) :=
  ⟨open_incl hf,fun k => open_square ((H.open_pair hf).1 k),open_square (H.open_pair hf).2⟩

/-- Continuous functions with support in an interior part of the face. -/
def Test (m : W.J × Space → ℝ) : Prop :=
  Continuous m ∧ ∃ c d R : ℝ, H.r < c ∧ d < H.r' ∧ ∀ q ∉ part W c d R, m q = 0

variable {H} {m : W.J × Space → ℝ} {u u' V V' : W.J × Space → ℂ} {U U' : Fin 3 → W.J × Space → ℂ}

theorem Test.mul (hm : H.Test m) {n : W.J × Space → ℝ} (hn : Continuous n) :
    H.Test fun q => m q * n q := by
  obtain ⟨hc,c,d,R,hr,hr',hz⟩ := hm
  exact ⟨hc.mul hn,c,d,R,hr,hr',fun q hq =>
    mul_eq_zero_of_left (hz q hq) _⟩

theorem Test.square (hm : H.Test m) {c d : ℝ} (R : ℝ) (hc : H.r < c) (hd : d < H.r') :
    MemLp m 2 (H.measure.restrict (part W c d R)) :=
  open_square hm.1.continuousOn c d R hc hd

theorem Test.integrable (hm : H.Test m) (hu : H.LocalSquare u) :
    Integrable (fun q => m q • u q) H.measure := by
  have h := hm
  obtain ⟨-,c,d,R,hr,hr',hz⟩ := h
  have hi : IntegrableOn (fun q => m q • u q) (part W c d R) H.measure :=
    memLp_one_iff_integrable.mp ((hu c d R hr hr').smul (hm.square R hr hr'))
  exact (integrableOn_iff_integrable_of_support_subset
    (Function.support_subset_iff'.mpr fun q hq => by rw [hz q hq,zero_smul])).mp hi

/-- Integrals against tests pass to limits in `L²_loc(dν_H)`. -/
theorem Test.limit (hm : H.Test m) {F : ℕ → W.J × Space → ℂ} (hF : ∀ j, H.LocalSquare (F j))
    (hu : H.LocalSquare u) (hl : H.LocalLimit F u) :
    Tendsto (fun j => ∫ q, m q • F j q ∂H.measure) atTop (𝓝 (∫ q, m q • u q ∂H.measure)) := by
  have h := hm
  obtain ⟨-,c,d,R,hr,hr',hz⟩ := h
  have hb := hm.square R hr hr'
  have hs (v : W.J × Space → ℂ) : ∫ q, m q • v q ∂H.measure =
      ∫ q in part W c d R, m q • v q ∂H.measure :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by rw [hz q hq,zero_smul]).symm
  simp only [hs]
  refine tendsto_integral_of_L1' _ (hm.integrable hu).integrableOn.aestronglyMeasurable
    (.of_forall fun j => (hm.integrable (hF j)).integrableOn) ?_
  have h₁ := ENNReal.Tendsto.const_mul (hl c d R hr hr') (.inr hb.2.ne)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  have he : (fun q => m q • F j q) - (fun q => m q • u q) = m • fun q => F j q - u q :=
    funext fun q => (smul_sub _ _ _).symm
  beta_reduce
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm (((hF j) c d R hr hr').1.sub (hu c d R hr hr').1) hb.1

theorem _root_.Curvature.ProductSlab.Face.Field.exists_part (Y : H.Field) : ∃ c d R : ℝ,
    H.r < c ∧ d < H.r' ∧ ∀ q : W.J × Space, q ∉ part W c d R →
      incl q ∉ ⋃ k, tsupport (Y.comp k) := by
  obtain ⟨c,d,R,hc,hd,hK⟩ := compact_cylinder Y.isCompact (iUnion_subset Y.support)
  exact ⟨c,d,R,hc,hd,fun q hq h => hq (hK h)⟩

theorem _root_.Curvature.ProductSlab.Face.Field.test (Y : H.Field) (k : Fin 3) :
    H.Test fun q => Y.comp k (incl q) := by
  obtain ⟨c,d,R,hc,hd,hz⟩ := Y.exists_part
  exact ⟨(Y.smooth k).continuous.comp incl_continuous,c,d,R,hc,hd,fun q hq =>
    Y.comp_zero (hz q hq) k⟩

theorem _root_.Curvature.ProductSlab.Face.Field.divergence_test (Y : H.Field) :
    H.Test Y.divergence := by
  obtain ⟨c,d,R,hc,hd,hz⟩ := Y.exists_part
  refine ⟨(H.factor_continuous.inv₀ fun q => (H.factor_pos q).ne').mul
    (continuous_finsetSum _ fun i _ => ?_),c,d,R,hc,hd,fun q hq => ?_⟩
  · exact (((Y.weighted_properties i).1.continuous_fderiv (by simp)).clm_apply
      continuous_const).comp incl_continuous
  · have h (i) : fderiv ℝ (Y.weighted i) (incl q) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hz q hq ((Y.weighted_properties i).2.2 (tsupport_fderiv_subset ℝ h))
    simp only [Field.divergence,h,zero_apply,Finset.sum_const_zero,mul_zero]

theorem pair_split (Y : H.Field) (U : Fin 3 → W.J × Space → ℂ) (V : W.J × Space → ℂ) :
    H.pair Y U V = fun q => ∑ k, (Y.comp k (incl q) • U k q +
      (Y.comp k (incl q) * H.normalComp k q) • V q) :=
  funext fun q => Finset.sum_congr rfl fun k _ => by rw [smul_add,smul_smul]

theorem pair_integrable (Y : H.Field) (hU : ∀ k, H.LocalSquare (U k)) (hV : H.LocalSquare V) :
    Integrable (H.pair Y U V) H.measure := by
  rw [pair_split]
  exact integrable_finsetSum _ fun k _ => ((Y.test k).integrable (hU k)).add
    (((Y.test k).mul (H.normalComp_continuous k)).integrable hV)

theorem pair_integral (Y : H.Field) (hU : ∀ k, H.LocalSquare (U k)) (hV : H.LocalSquare V) :
    ∫ q, H.pair Y U V q ∂H.measure = ∑ k, (∫ q, Y.comp k (incl q) • U k q ∂H.measure +
      ∫ q, (Y.comp k (incl q) * H.normalComp k q) • V q ∂H.measure) := by
  have h₁ (k) := (Y.test k).integrable (hU k)
  have h₂ (k) := ((Y.test k).mul (H.normalComp_continuous k)).integrable hV
  rw [pair_split]
  refine (integral_finsetSum _ fun k _ => (h₁ k).add (h₂ k)).trans ?_
  exact Finset.sum_congr rfl fun k _ => integral_add (h₁ k) (h₂ k)

/-- (U,V) is the weak derivative pair `(∇_Pu,ℓu)` on the interior of the face. -/
structure IsGradient (H : Face D W) (u : W.J × Space → ℂ) (U : Fin 3 → W.J × Space → ℂ)
    (V : W.J × Space → ℂ) : Prop where
  value : H.LocalSquare u
  grad : ∀ k, H.LocalSquare (U k)
  ray : H.LocalSquare V
  tangent : ∀ᵐ q ∂H.measure, ∑ k, H.normalComp k q • U k q = 0
  pairing : ∀ Y : H.Field, ∫ q, H.pair Y U V q ∂H.measure =
    -∫ q, Y.divergence q • u q ∂H.measure

/-- Classical derivatives are weak derivatives. -/
theorem classical_gradient (H : Face D W) {f : ℝ × Space → ℂ}
    (hf : ContDiffOn ℝ ∞ f (openStrip W.a W.b)) :
    H.IsGradient (fun q => f (incl q)) (H.gradOf f) (H.rayOf f) := by
  obtain ⟨h₀,h₁,h₂⟩ := H.open_locals hf
  refine ⟨h₀,h₁,h₂,.of_forall (H.gradOf_tangent f),fun Y => ?_⟩
  have hp := Y.weighted_properties
  have hw : ∀ z ∈ openStrip W.a W.b,
      ∑ i, Y.weighted i z * fderiv ℝ H.phaseAt z (direction (d := 3) i) = 0 := fun z hz => by
    refine (Y.weighted_deriv hz (open_differentiable H.phase_open hz)).trans ?_
    rw [Finset.sum_eq_zero fun k _ => ?_,smul_zero]
    rw [smul_eq_mul (timeD _ _ _ _),smul_eq_mul (D.frameD _ _ _),mul_comm,sub_self,smul_zero]
  have h := H.levels_parts (fun i => (hp i).1.of_le (by simp)) (fun i => (hp i).2.1)
    (fun i => (hp i).2.2.trans (iUnion_subset Y.support_open)) hw (hf.of_le (by simp)) H.c
  simp only [H.open_parts hf Y] at h
  have hz : ∀ q : W.J × Space, q ∉ {q : W.J × Space | q.1.val ∈ Icc H.r H.r'} →
      H.pair Y (H.gradOf f) (H.rayOf f) q + Y.divergence q • f (incl q) = 0 := fun q hq => by
    have hn : incl q ∉ ⋃ k, tsupport (Y.comp k) := fun h =>
      hq (Ioo_subset_Icc_self (iUnion_subset Y.support h).1)
    have h₃ (i) : fderiv ℝ (Y.weighted i) (incl q) = 0 := image_eq_zero_of_notMem_tsupport
      fun h => hn ((hp i).2.2 (tsupport_fderiv_subset ℝ h))
    rw [show H.pair Y (H.gradOf f) (H.rayOf f) q = 0 from
      Finset.sum_eq_zero fun k _ => by rw [Y.comp_zero hn,zero_smul]]
    simp only [Field.divergence,h₃,zero_apply,Finset.sum_const_zero,mul_zero,zero_smul,add_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at h
  exact eq_neg_of_add_eq_zero_left
    ((integral_add (pair_integrable Y h₁ h₂) (Y.divergence_test.integrable h₀)).symm.trans h)

/-- Weak derivative pairs pass to limits in `L²_loc(dν_H)`. -/
theorem IsGradient.limit {F G : ℕ → W.J × Space → ℂ} {E : ℕ → Fin 3 → W.J × Space → ℂ}
    (hj : ∀ j, H.IsGradient (F j) (E j) (G j)) (hu : H.LocalSquare u)
    (hU : ∀ k, H.LocalSquare (U k)) (hV : H.LocalSquare V) (l : H.LocalLimit F u)
    (lU : ∀ k, H.LocalLimit (fun j => E j k) (U k)) (lV : H.LocalLimit G V) :
    H.IsGradient u U V := by
  refine ⟨hu,hU,hV,?_,fun Y => ?_⟩
  · refine H.ae_of_core fun n => ?_
    obtain ⟨hc,hd⟩ := H.core_bounds n
    set μ := H.measure.restrict (H.core n) with hμ
    have hN (k q) : ‖H.normalComp k q‖ ≤ 1 := by
      rw [Real.norm_eq_abs,← sq_le_one_iff_abs_le_one,← H.normalComp_unit q]
      exact Finset.single_le_sum (f := fun i => H.normalComp i q ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    have m₁ (k) : AEStronglyMeasurable (U k) μ := (hU k _ _ _ hc hd).1
    have m₂ (j k) : AEStronglyMeasurable (E j k) μ := ((hj j).grad k _ _ _ hc hd).1
    have mN (k) : AEStronglyMeasurable (H.normalComp k) μ :=
      (H.normalComp_continuous k).aestronglyMeasurable
    have ms : AEStronglyMeasurable (fun q => ∑ k, H.normalComp k q • U k q) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => (mN k).smul (m₁ k)
    have h : eLpNorm (fun q => ∑ k, H.normalComp k q • U k q) 2 μ = 0 := by
      have hl := tendsto_finsetSum Finset.univ fun k _ => lU k _ _ n hc hd
      rw [Finset.sum_const_zero] at hl
      refine le_antisymm (ge_of_tendsto' hl fun j => ?_) zero_le
      have he : (fun q => ∑ k, H.normalComp k q • U k q) =ᵐ[μ]
          ∑ k, fun q => (-H.normalComp k q) • (E j k q - U k q) := by
        filter_upwards [ae_restrict_of_ae (hj j).tangent] with q hq
        rw [Finset.sum_apply]
        simp only [neg_smul,smul_sub,Finset.sum_sub_distrib]
        rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib,hq,neg_zero,zero_sub,neg_neg]
      rw [eLpNorm_congr_ae he]
      refine (eLpNorm_sum_le (fun k _ => (mN k).neg.smul ((m₂ j k).sub (m₁ k)))
        one_le_two).trans (Finset.sum_le_sum fun k _ => eLpNorm_mono fun q => ?_)
      change ‖(-H.normalComp k q) • (E j k q - U k q)‖ ≤ _
      rw [norm_smul,norm_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN k q)
    exact (eLpNorm_eq_zero_iff ms two_ne_zero).mp h
  · have h₁ : Tendsto (fun j => ∫ q, H.pair Y (E j) (G j) q ∂H.measure) atTop
        (𝓝 (∫ q, H.pair Y U V q ∂H.measure)) := by
      rw [pair_integral Y hU hV]
      refine (tendsto_finsetSum _ fun k _ => ((Y.test k).limit (fun j => (hj j).grad k) (hU k)
        (lU k)).add (((Y.test k).mul (H.normalComp_continuous k)).limit (fun j => (hj j).ray) hV
          lV)).congr fun j => ?_
      exact (pair_integral Y (hj j).grad (hj j).ray).symm
    refine tendsto_nhds_unique h₁ ?_
    exact (Y.divergence_test.limit (fun j => (hj j).value) hu l).neg.congr
      fun j => ((hj j).pairing Y).symm

theorem IsGradient.congr (h : H.IsGradient u U V) (hu : u =ᵐ[H.measure] u')
    (hU : ∀ k, U k =ᵐ[H.measure] U' k) (hV : V =ᵐ[H.measure] V') : H.IsGradient u' U' V' := by
  have hr {s : Set (W.J × Space)} {v v' : W.J × Space → ℂ} (h : v =ᵐ[H.measure] v') :
      v =ᵐ[H.measure.restrict s] v' := ae_restrict_of_ae h
  refine ⟨fun c d R hc hd => (h.value c d R hc hd).ae_eq (hr hu),
    fun k c d R hc hd => (h.grad k c d R hc hd).ae_eq (hr (hU k)),
    fun c d R hc hd => (h.ray c d R hc hd).ae_eq (hr hV),?_,fun Y => ?_⟩
  · filter_upwards [h.tangent,ae_all_iff.mpr hU] with q hq hk
    simp only [← hk]
    exact hq
  · refine Eq.trans (integral_congr_ae ?_) ((h.pairing Y).trans (congrArg Neg.neg
      (integral_congr_ae ?_)))
    · filter_upwards [hV,ae_all_iff.mpr hU] with q hq hk
      simp only [pair,← hk,← hq]
    · filter_upwards [hu] with q hq
      rw [hq]

/-- The field with the single component ψ in the direction `e_k + N_kT`. -/
def single (H : Face D W) (k : Fin 3) {ψ : ℝ × Space → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openStrip H.r H.r') : H.Field where
  comp i := if i = k then ψ else 0
  smooth i := by split_ifs; exacts [hψ,contDiff_const]
  compact i := by split_ifs; exacts [hc,HasCompactSupport.zero]
  support i := by
    split_ifs
    · exact hs
    · rw [tsupport_zero]
      exact empty_subset _

/-- The weak derivative pair is unique almost everywhere on the face. -/
theorem IsGradient.unique (h : H.IsGradient u U V) (h' : H.IsGradient u U' V') :
    (∀ k, U k =ᵐ[H.measure] U' k) ∧ V =ᵐ[H.measure] V' := by
  let g (k : Fin 3) (q : W.J × Space) : ℂ := (U k q - U' k q) + H.normalComp k q • (V q - V' q)
  have hN {v : W.J × Space → ℂ} (hv : H.LocalSquare v) (k) :
      H.LocalSquare fun q => H.normalComp k q • v q := fun c d R hc hd => by
    refine (hv c d R hc hd).of_le ((H.normalComp_continuous k).aestronglyMeasurable.smul
      (hv c d R hc hd).1) (.of_forall fun q => ?_)
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs,← sq_le_one_iff_abs_le_one,← H.normalComp_unit q]
    exact Finset.single_le_sum (f := fun i => H.normalComp i q ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  have hdV : H.LocalSquare fun q => V q - V' q := fun c d R hc hd =>
    (h.ray c d R hc hd).sub (h'.ray c d R hc hd)
  have hdU (k) : H.LocalSquare fun q => U k q - U' k q := fun c d R hc hd =>
    (h.grad k c d R hc hd).sub (h'.grad k c d R hc hd)
  have hg (k) : H.LocalSquare (g k) := fun c d R hc hd =>
    (hdU k c d R hc hd).add (hN hdV k c d R hc hd)
  have hz (k) : ∀ᵐ q ∂H.measure, g k q = 0 := by
    let G (z : ℝ × Space) : ℂ := g k (projIcc W.a W.b W.lt.le z.1,z.2)
    have hG (q : W.J × Space) : G (incl q) = g k q :=
      congrArg (g k) (Prod.ext (projIcc_val W.lt.le q.1) rfl)
    have hm := incl_measurable W
    have hl : LocallyIntegrableOn G (openStrip H.r H.r') (H.measure.map incl) := by
      refine (locallyIntegrableOn_iff (openStrip H.r H.r').isOpen.isLocallyClosed).mpr
        fun K hK hKc => ?_
      obtain ⟨c,d,R,hc,hd,hs⟩ := compact_cylinder hKc hK
      refine IntegrableOn.mono_set (hm.integrableOn_map_iff.mpr ?_) hs
      haveI : IsFiniteMeasure (H.measure.restrict (part W c d R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact H.part_finite c d R⟩
      have he : G ∘ incl = g k := funext hG
      rw [he]
      exact (hg k c d R hc hd).integrable one_le_two
    have ht := (openStrip H.r H.r').isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
      fun ψ hψ hc hs => by
        rw [hm.integral_map]
        simp only [hG]
        have h₁ := h.pairing (H.single k hψ hc hs)
        have h₂ := h'.pairing (H.single k hψ hc hs)
        have h₃ := sub_eq_zero.mpr (h₁.trans h₂.symm)
        rw [← integral_sub (pair_integrable _ h.grad h.ray) (pair_integrable _ h'.grad h'.ray)]
          at h₃
        refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) h₃
        have he (U : Fin 3 → W.J × Space → ℂ) (V : W.J × Space → ℂ) :
            H.pair (H.single k hψ hc hs) U V q = ψ (incl q) • (U k q + H.normalComp k q • V q) := by
          refine (Finset.sum_eq_single k (fun i _ hi => ?_) fun h =>
            absurd (Finset.mem_univ k) h).trans ?_
          · simp only [single,if_neg hi,Pi.zero_apply,zero_smul]
          · simp only [single,if_true]
        beta_reduce
        rw [he,he,← smul_sub]
        refine congrArg (ψ (incl q) • ·) ?_
        change U k q - U' k q + H.normalComp k q • (V q - V' q) = _
        rw [smul_sub]
        abel
    have h₁ := hm.ae_map_iff.mp ht
    refine H.ae_of_core fun n => (ae_restrict_iff' (H.core_measurable n)).mpr ?_
    filter_upwards [h₁] with q hq hn
    rw [← hG q]
    exact hq (cylinder_open _ (H.core_bounds n).1 (H.core_bounds n).2 hn)
  have hV : V =ᵐ[H.measure] V' := by
    filter_upwards [ae_all_iff.mpr hz,h.tangent,h'.tangent] with q hq h₁ h₂
    have h₃ : ∑ k, H.normalComp k q • g k q = V q - V' q := by
      simp only [g,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_smul,
        h₁,h₂,← Finset.sum_smul]
      rw [show ∑ k, H.normalComp k q * H.normalComp k q = 1 by
        simpa only [pow_two] using H.normalComp_unit q,one_smul,one_smul,sub_zero,zero_add]
    refine sub_eq_zero.mp (h₃.symm.trans (Finset.sum_eq_zero fun k _ => ?_))
    rw [hq k,smul_zero]
  refine ⟨fun k => ?_,hV⟩
  filter_upwards [hz k,hV] with q hq h₁
  have h₂ : (U k q - U' k q) + H.normalComp k q • (V q - V' q) = 0 := hq
  rw [h₁,sub_self,smul_zero,add_zero] at h₂
  exact sub_eq_zero.mp h₂

end Face
end Curvature.ProductSlab
