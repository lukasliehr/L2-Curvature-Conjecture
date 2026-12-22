import Curvature.Optical.Massive.Correction.Differentiation.Increment
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# L² representation of the time-test functional

For `st:a16-massive:correction`, step 2. A real Hilbert pairing
suffices even on the underlying space of a complex Hilbert space.
The bound descends through the L² classes of smooth compact tests.
Hahn–Banach followed by Riesz gives the representing vector without
requiring pointwise differentiability of a Hilbert-valued path.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

open Fourier.TimeSlices (window length interval_eq interval_integrable)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem represent [CompleteSpace E] {A : Type*} [AddCommGroup A] [Module ℝ A]
    (T : A →ₗ[ℝ] E) (q : A →ₗ[ℝ] ℝ) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ a, ‖q a‖ ≤ K * ‖T a‖) :
    ∃ z : E, ‖z‖ ≤ K ∧ ∀ a, ⟪T a,z⟫_ℝ = q a := by
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (y : T.range) : T (g y) = y.val := congrArg Subtype.val (LinearMap.congr_fun hg y)
  have hc (y : T.range) : ‖(q.comp g) y‖ ≤ K * ‖y‖ := (hb _).trans_eq (by rw [he]; rfl)
  let L := (q.comp g).mkContinuous K hc
  obtain ⟨r,hr,hn⟩ := exists_extension_norm_eq T.range L
  refine ⟨(InnerProductSpace.toDual ℝ E).symm r,
    ((InnerProductSpace.toDual ℝ E).symm.norm_map r).trans_le
      (hn.trans_le (L.opNorm_le_bound hk hc)), fun a => ?_⟩
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  have ha := hr (T.rangeRestrict a)
  change r (T a) = q (g (T.rangeRestrict a)) at ha
  have hz := hb (g (T.rangeRestrict a) - a)
  rw [map_sub,map_sub,he,show (T.rangeRestrict a).val = T a from rfl,sub_self,norm_zero,mul_zero] at hz
  exact ha.trans (sub_eq_zero.mp (norm_le_zero_iff.mp hz))

variable {s : ℝ}

abbrev Tests (s : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓(window 0 s,E)

theorem mem (v : Tests s E) : MemLp v 2 (length 0 s) :=
  v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport

def testMap (s : ℝ) : Tests s E →ₗ[ℝ] Lp E 2 (length 0 s) where
  toFun v := (mem v).toLp v
  map_add' v w := Lp.ext ((mem (v+w)).coeFn_toLp.trans (((mem v).coeFn_toLp.add
    (mem w).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' c v := Lp.ext ((mem (c • v)).coeFn_toLp.trans (((mem v).coeFn_toLp.const_smul c).symm.trans
    (Lp.coeFn_smul _ _).symm))

theorem testMap_ae (v : Tests s E) : ⇑(testMap s v) =ᵐ[length 0 s] v := (mem v).coeFn_toLp

variable {F : ℝ → E} {l : ℝ → ℝ}

private theorem integral_pair (hc : ContinuousOn F (Icc 0 s)) (v : Tests s E) :
    Integrable (fun t => ⟪deriv v t,F t⟫_ℝ) (length 0 s) :=
  (((v.contDiff.continuous_deriv (by simp)).continuousOn.inner hc).integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

def pairing (hc : ContinuousOn F (Icc 0 s)) : Tests s E →ₗ[ℝ] ℝ where
  toFun v := -(∫ t, ⟪deriv v t,F t⟫_ℝ ∂length 0 s)
  map_add' v w := by
    have he (t : ℝ) : deriv (v+w : Tests s E) t = deriv v t + deriv w t :=
      deriv_add (v.contDiff.differentiable (by simp) t) (w.contDiff.differentiable (by simp) t)
    simp only [he,inner_add_left,integral_add (integral_pair hc v) (integral_pair hc w),neg_add]
  map_smul' c v := by
    have he (t : ℝ) : deriv (c • v : Tests s E) t = c • deriv v t :=
      deriv_const_smul c (v.contDiff.differentiable (by simp) t)
    simp only [he,real_inner_smul_left,integral_const_mul,RingHom.id_apply,smul_eq_mul,mul_neg]

theorem pairing_bound (hs : 0 < s) (hc : ContinuousOn F (Icc 0 s))
    (hl : MemLp l 2 (length 0 s)) (hp : ∀ t ∈ Icc 0 s, 0 ≤ l t)
    (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, a ≤ b → ‖F b-F a‖ ≤ ∫ t in a..b, l t)
    (v : Tests s E) : ‖pairing hc v‖ ≤ lpNorm l 2 (length 0 s) * ‖testMap s v‖ := by
  have h₀ : v 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl _) (v.tsupport_subset h).1)
  have hs' : v s = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl _) (v.tsupport_subset h).2)
  have hv := test_bound hs hc (v.contDiff.of_le (by simp)) h₀ hs'
    (interval_integrable (hl.integrable (by norm_num)) ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩) hp hi
  rw [interval_eq hs.le,interval_eq hs.le] at hv
  change ‖-(∫ t, ⟪deriv v t,F t⟫_ℝ ∂length 0 s)‖ ≤ _
  rw [norm_neg]
  refine hv.trans ?_
  have he := real_inner_le_norm (hl.toLp _) ((mem v).norm.toLp _)
  rw [L2.inner_def,Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm,toReal_eLpNorm hl.1] at he
  rw [show testMap s v = (mem v).toLp _ from rfl,Lp.norm_toLp]
  refine Eq.trans_le ?_ he
  apply integral_congr_ae
  filter_upwards [hl.coeFn_toLp,(mem v).norm.coeFn_toLp] with t ht ht'
  rw [ht,ht',Real.inner_apply,mul_comm]

end Curvature.Optical.Massive.Correction.Differentiation
