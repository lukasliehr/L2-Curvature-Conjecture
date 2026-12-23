import Curvature.ProductSlab.Cut
import Curvature.ProductSlab.Exterior
import Curvature.ProductSlab.FaceFrame
import Curvature.TransportCap.Squares

/-!
# Time localization of the multiplier

Lemma `st:fd156-1:restriction`. A test on a window is constant outside a ball. After subtracting
this constant and multiplying by a cutoff in time it extends by zero to a test on the full product.
Its spatial derivatives are the ones of the original test times the cutoff, so that its right norms
are not larger. The full condition bounds the integral over the part where the cutoff is one, and
these parts exhaust the window up to the two null caps.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test differentialSupport)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut
open Optical.Slab (side)
open TransportCap (square_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- A smooth function on `ℝ × ℝ³` restricts to a smooth scalar on the product. -/
theorem smooth_restrict {J : Time.Domain} {F : Event → ℝ} (hF : ContDiff ℝ ∞ F) :
    SmoothScalar A (F ∘ incl : J × Space → ℝ) :=
  smooth_scalar fun z _ => ⟨univ,F,isOpen_univ,mem_univ z,hF.contDiffOn,.rfl⟩

section Cutoff

variable {S : ℝ} {W : Window S} {f : W.J × Space → ℝ} {χ : ℝ → ℝ} {c : ℝ}

/-- The product `χ(t)(f - c)`, extended by zero in time. -/
def cutoff (W : Window S) (χ : ℝ → ℝ) (c : ℝ) (f : W.J × Space → ℝ) (z : Event) : ℝ :=
  χ z.1 * (ext f z - c)

theorem cutoff_smooth (hf : SmoothScalar A f) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo W.a W.b) : ContDiff ℝ ∞ (cutoff W χ c f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 ∈ Ioo W.a W.b
  · have hm : side W.J.carrier Space ∈ 𝓝 z :=
      prod_mem_nhds (Icc_mem_nhds hz.1 hz.2) univ_mem
    have he := ((ext_smooth hf).smooth z ⟨Ioo_subset_Icc_self hz,mem_univ _⟩).contDiffAt hm
    exact (hχ.comp contDiff_fst).contDiffAt.mul (he.sub contDiffAt_const)
  · have h : ∀ᶠ y : Event in 𝓝 z, y.1 ∉ tsupport χ :=
      continuous_fst.continuousAt.eventually
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hz (hs h))
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h.mono fun y hy => ?_)
    rw [cutoff,image_eq_zero_of_notMem_tsupport hy,zero_mul]

/-- The full differential of a scalar vanishes where the scalar is locally constant. -/
theorem deriv_eventually {J : Time.Domain} {u : J × Space → ℝ} {q : J × Space} {a : ℝ}
    (h : ∀ᶠ p in 𝓝 q, u p = a) : mvfderiv A u q = 0 := by
  have he : u =ᶠ[𝓝 q] fun _ => a := h
  exact he.mfderiv_eq.trans mfderiv_const

theorem cutoff_test (V : Window S) (hf : SmoothScalar A f) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo W.a W.b) {R : ℝ} (hc : ∀ q : W.J × Space, R < ‖q.2‖ → f q = c) :
    Test A (cutoff W χ c f ∘ incl : V.J × Space → ℝ) := by
  refine ⟨smooth_restrict (cutoff_smooth hf hχ hs),?_⟩
  have hk : IsCompact ((univ : Set V.J) ×ˢ Metric.closedBall (0:Space) R) :=
    (isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp isCompact_Icc)).prod
      (isCompact_closedBall _ _)
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => ?_) hk.isClosed)
  by_contra hn
  have hR : R < ‖q.2‖ := by
    by_contra! h
    exact hn ⟨mem_univ _,mem_closedBall_zero_iff.mpr h⟩
  refine hq (deriv_eventually (a := 0) ?_)
  filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hR] with p hp
  by_cases hW : p.1.val ∈ W.J.carrier
  · have h : ext f (incl p) = c := (ext_incl f (⟨p.1.val,hW⟩,p.2)).trans (hc _ hp)
    rw [Function.comp_apply,cutoff,h,sub_self,mul_zero]
  · have h : p.1.val ∉ tsupport χ := fun h => hW (Ioo_subset_Icc_self (hs h))
    rw [Function.comp_apply,cutoff,incl,image_eq_zero_of_notMem_tsupport h,zero_mul]

/-- Outside the window the differential of the extended test vanishes. -/
theorem cutoff_outside (V : Window S) (hs : tsupport χ ⊆ Ioo W.a W.b) {q : V.J × Space}
    (hq : q.1.val ∉ W.J.carrier) : mvfderiv A (cutoff W χ c f ∘ incl : V.J × Space → ℝ) q = 0 := by
  refine deriv_eventually (a := 0) ?_
  have hc : Continuous fun p : V.J × Space => p.1.val :=
    continuous_subtype_val.comp continuous_fst
  filter_upwards [hc.continuousAt.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds
    fun h => hq (Ioo_subset_Icc_self (hs h)))] with p hp
  rw [Function.comp_apply,cutoff,incl,image_eq_zero_of_notMem_tsupport hp,zero_mul]

/-- The spatial derivatives of the localized test are the original ones times the cutoff. -/
theorem cutoff_d (D : Framed S) (hf : SmoothScalar A f) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo W.a W.b) (q : W.J × Space) :
    (D.setting W).d (cutoff W χ c f ∘ incl) q = χ q.1.val • (D.setting W).d f q := by
  obtain ⟨r,x⟩ := q
  funext i
  have hd : DifferentiableAt ℝ (fun y => f (r,y)) x :=
    (contMDiff_iff_contDiff.mp (slice_scalar hf r)).differentiable (by simp) x
  have he : (fun y => (cutoff W χ c f ∘ incl) (r,y)) = fun y => χ r.val * (f (r,y) - c) :=
    funext fun y => congrArg (fun a => χ r.val * (a - c)) (ext_incl f (r,y))
  rw [D.d_slice W (smooth_restrict (cutoff_smooth hf hχ hs)),he,fderiv_const_mul (hd.sub_const c),
    fderiv_sub_const,Pi.smul_apply,D.d_slice W hf]
  rfl

end Cutoff

section Scaling

variable {S : ℝ} {D : Data S} {W : Window S} {f g : W.J × Space → ℝ} {q : W.J × Space} {a : ℝ}

theorem gradLen_scale (C : Framed S) (h : (C.setting W).d g q = a • (C.setting W).d f q)
    (ha : |a| ≤ 1) : gradLen (C.setting W) g q ≤ gradLen (C.setting W) f q := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [h,Pi.smul_apply,smul_eq_mul,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one a).mpr ha)

theorem Face.screen_scale (H : Face D W) (h : (D.setting W).d g q = a • (D.setting W).d f q)
    (ha : |a| ≤ 1) : H.screen g q ≤ H.screen f q := by
  have he : H.screen g q ^ 2 = a ^ 2 * H.screen f q ^ 2 := by
    rw [H.screen_frame,H.screen_frame,h]
    simp only [arraySq,Pi.smul_apply,smul_eq_mul,mul_pow,mul_left_comm _ a,← Finset.mul_sum]
    ring
  refine le_of_sq_le_sq ?_ (H.screen_nonneg q f)
  rw [he]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one a).mpr ha)

end Scaling

namespace Data

variable {S : ℝ} (D : Data S) (W : Window S) {f : W.J × Space → ℝ} {χ : ℝ → ℝ} {c β : ℝ}

/-- The right norms of the localized test are at most the ones of the original test. -/
theorem multiplierNorm_cutoff (hf : SmoothScalar A f) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo W.a W.b) (h₁ : ∀ t, |χ t| ≤ 1) :
    D.multiplierNorm D.full (cutoff W χ c f ∘ incl) ≤ D.multiplierNorm W f := by
  have h : W.J.carrier ⊆ D.full.J.carrier := W.sub
  set g : D.full.J × Space → ℝ := cutoff W χ c f ∘ incl with hg
  have hgs : SmoothScalar A g := smooth_restrict (cutoff_smooth hf hχ hs)
  have hgc : g ∘ cut h = cutoff W χ c f ∘ incl := rfl
  refine add_le_add (iSup_le fun H => ?_) (iSup_le fun r => ?_)
  · have hz : H.norm 2 (H.screen g) =
        eLpNorm (H.screen g) 2 (H.measure.restrict {q | q.1.val ∈ W.J.carrier}) := by
      refine (eLpNorm_restrict_eq_of_support_subset fun q hq => ?_).symm
      by_contra hn
      exact hq (H.screen_zero (cutoff_outside D.full hs hn))
    rw [hz]
    rcases H.trim_cases h with h₀ | ⟨H',-,-,-,-,-,hm,hd⟩
    · rw [h₀,eLpNorm_measure_zero]
      exact zero_le
    · rw [← hm,(cut_measurableEmbedding h).eLpNorm_map_measure]
      refine le_trans (eLpNorm_mono fun q => ?_) (le_iSup (fun H : Face D W =>
        H.norm 2 (H.screen f)) H')
      rw [Function.comp_apply,← (hd g hgs q).1,hgc,Real.norm_of_nonneg (H'.screen_nonneg q _),
        Real.norm_of_nonneg (H'.screen_nonneg q _)]
      exact H'.screen_scale (cutoff_d D.toFramed hf hχ hs q) (h₁ _)
  · by_cases hr : r.val ∈ W.J.carrier
    · refine le_trans (eLpNorm_mono fun x => ?_) (le_iSup (D.norm W 2 (gradLen (D.setting W) f))
        ⟨r.val,hr⟩)
      have hd : (D.setting D.full).d g (r,x) = (D.setting W).d (cutoff W χ c f ∘ incl)
          (⟨r.val,hr⟩,x) := (D.d_cut h hgs.mdifferentiable (⟨r.val,hr⟩,x)).symm
      have he : gradLen (D.setting D.full) g (r,x) =
          gradLen (D.setting W) (cutoff W χ c f ∘ incl) (⟨r.val,hr⟩,x) :=
        congrArg (fun v => √(arraySq v)) hd
      rw [he,Real.norm_of_nonneg (gradLen_nonneg _ _ _),Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
      exact gradLen_scale D.toFramed (cutoff_d D.toFramed hf hχ hs _) (h₁ _)
    · have hz : (fun x => gradLen (D.setting D.full) g (r,x)) = fun _ => 0 := by
        funext x
        have hd : (D.setting D.full).d g (r,x) = 0 := by
          funext i
          rw [Connection.Setting.d,Connection.D,cutoff_outside D.full hs hr,zero_apply]
          rfl
        rw [gradLen,hd]
        simp [arraySq]
      rw [Framed.norm,hz,eLpNorm_zero']
      exact zero_le

variable {D W}

/-- The multiplier condition on the full product bounds the part of the contraction over a closed
interval in the interior of the window. -/
theorem Multiplier.inner (h : D.Multiplier D.full β) (hf : Test A f) (α γ : Fin 4) {a b : ℝ}
    (ha : W.a < a) (hb : b < W.b) : ∫⁻ q in {q : W.J × Space | q.1.val ∈ Icc a b},
      ‖D.contraction W α γ f q‖ₑ ^ 2 ∂D.vol W ≤
        (ENNReal.ofReal β * D.multiplierNorm W f) ^ 2 := by
  obtain ⟨c,R,-,hc⟩ := test_exterior hf
  obtain ⟨χ,hχ,-,hr,h₁,hs⟩ :=
    smooth_compact_cutoff isOpen_Ioo isCompact_Icc (Icc_subset_Ioo ha hb)
  have hi : W.J.carrier ⊆ D.full.J.carrier := W.sub
  let g : D.full.J × Space → ℝ := cutoff W χ c f ∘ incl
  have hg : Test A g := cutoff_test D.full hf.smooth hχ hs fun q hq => (hc q hq).1
  have he (q : W.J × Space) (hq : q.1.val ∈ Icc a b) :
      D.contraction W α γ f q = D.contraction D.full α γ g (cut hi q) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : (D.setting W).d f q = (D.setting D.full).d g (cut hi q) := by
      rw [← D.d_cut hi hg.smooth.mdifferentiable q]
      refine ((cutoff_d D.toFramed (c := c) hf.smooth hχ hs q).trans ?_).symm
      rw [h₁ hq,Pi.one_apply,one_smul]
    have hA : Atoms.connection (D.setting W) j.succ q =
        Atoms.connection (D.setting D.full) j.succ (cut hi q) :=
      congrArg Connection.lower (D.A_cut hi j.succ q)
    rw [hd,hA]
  calc _ = ∫⁻ q in {q : W.J × Space | q.1.val ∈ Icc a b},
          ‖D.contraction D.full α γ g (cut hi q)‖ₑ ^ 2 ∂D.vol W :=
        setLIntegral_congr_fun (time_measurable W.J measurableSet_Icc) fun q hq => by rw [he q hq]
    _ ≤ ∫⁻ q, ‖D.contraction D.full α γ g (cut hi q)‖ₑ ^ 2 ∂D.vol W := setLIntegral_le_lintegral _ _
    _ = D.total W 2 (D.contraction D.full α γ g ∘ cut hi) ^ 2 := (square_norm _).symm
    _ ≤ (ENNReal.ofReal β * D.multiplierNorm D.full g) ^ 2 :=
      pow_le_pow_left' ((D.total_cut_le hi 2 _).trans (h.bound α γ g hg)) 2
    _ ≤ _ := pow_le_pow_left' (mul_le_mul_right (D.multiplierNorm_cutoff W hf.smooth hχ hs
      fun t => abs_le.mpr ⟨by linarith [(hr t).1],(hr t).2⟩) _) 2

/-- Integrals over a window are suprema of integrals over inner closed intervals. -/
theorem _root_.Curvature.ProductSlab.Framed.lintegral_inner (D : Framed S)
    (F : W.J × Space → ℝ≥0∞) {B : ℝ≥0∞} (h : ∀ a b, W.a < a → b < W.b →
      ∫⁻ q in {q : W.J × Space | q.1.val ∈ Icc a b}, F q ∂D.vol W ≤ B) :
    ∫⁻ q, F q ∂D.vol W ≤ B := by
  let δ (n : ℕ) : ℝ := (W.b - W.a) / (n + 3)
  have hW := sub_pos.mpr W.lt
  have hδ (n : ℕ) : 0 < δ n := div_pos hW (by positivity)
  let s (n : ℕ) : Set (W.J × Space) := {q | q.1.val ∈ Icc (W.a + δ n) (W.b - δ n)}
  have hm : Monotone s := by
    refine monotone_nat_of_le_succ fun n => fun q hq => ?_
    have hd : δ (n + 1) ≤ δ n := by
      refine div_le_div_of_nonneg_left hW.le (by positivity) ?_
      push_cast
      linarith
    exact ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have hu : (⋃ n, s n)ᶜ ⊆ {q | q.1.val = W.a} ∪ {q | q.1.val = W.b} := by
    intro q hq
    by_contra hn
    rw [mem_union,not_or] at hn
    have ha : 0 < q.1.val - W.a := sub_pos.mpr (lt_of_le_of_ne q.1.property.1 fun h => hn.1 h.symm)
    have hb : 0 < W.b - q.1.val := sub_pos.mpr (lt_of_le_of_ne q.1.property.2 hn.2)
    have hl : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n,hn₁,hn₂⟩ := ((hl.eventually_lt_const ha).and (hl.eventually_lt_const hb)).exists
    exact hq (mem_iUnion.mpr ⟨n,by linarith,by linarith⟩)
  have hz : D.vol W (⋃ n, s n)ᶜ = 0 :=
    measure_mono_null hu (measure_union_null (D.vol_slice W _) (D.vol_slice W _))
  rw [← setLIntegral_univ,← setLIntegral_congr (ae_eq_univ.mpr hz),
    setLIntegral_iUnion_of_directed _ (hm.directed_le)]
  exact iSup_le fun n => h _ _ (by linarith [hδ n]) (by linarith [hδ n])

/-- Lemma `st:fd156-1:restriction`: the multiplier condition on `[0,S]` holds on every closed
subinterval of positive length, with the norms and suprema over this subinterval. -/
theorem Multiplier.restrict (h : D.Multiplier D.full β) (W : Window S) : D.Multiplier W β := by
  refine ⟨h.nonneg,fun α γ f hf => ?_⟩
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
  rw [Framed.total,square_norm]
  exact D.lintegral_inner _ fun a b ha hb => h.inner hf α γ ha hb

/-- On each window the same right side bounds `∑_j k_{ji} e_j f`. -/
theorem Multiplier.boost (h : D.Multiplier D.full β) (W : Window S) (i : Fin 3)
    (f : W.J × Space → ℝ) (hf : Test A f) :
    D.total W 2 (fun q => ∑ j : Fin 3, (D.setting W).k j i q * (D.setting W).d f q j) ≤
      ENNReal.ofReal β * D.multiplierNorm W f := by
  refine le_of_eq_of_le (congrArg _ (funext fun q => ?_)) ((h.restrict W).bound 0 i.succ f hf)
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· * _) ((D.setting W).boost_entries q j i).2.2.2.2.1.symm

end Data
end Curvature.ProductSlab
