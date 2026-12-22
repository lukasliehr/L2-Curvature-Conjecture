import Curvature.Optical.CutTrace.Weak
import Curvature.Sharp.Setting

/-!
# Integrable weak time derivatives give all-time Sobolev increments

For `st:a16-null-curvature:trace`, first integrate at fixed spatial
label and then exchange integrals on the compact support of a test.
This avoids any assumption of strong measurability for a chosen family
of fractional Sobolev representatives. The increment is obtained also
at the two endpoints.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz)

variable {s t a B : ℝ} {F G : ℝ × X → ℝ} {M : ℝ → ℝ}

local notation "I" => Icc (0:ℝ) s
local notation "W" => Set.prod (Icc (0:ℝ) s) (univ : Set X)

theorem slice_continuous (hf : ContinuousOn F W) (ht : t ∈ I) :
    Continuous (fun x => F (t,x)) :=
  continuousOn_univ.mp (hf.comp (f := fun x => (t,x))
    (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht,trivial⟩))

theorem test_joint (hg : ContinuousOn G W) (ht : t ∈ I) (φ : Test 2 ℂ) :
    Integrable (fun z : ℝ × X => φ z.2 * (G z : ℂ)) (slab t) := by
  let S := (univ : Set ℝ) ×ˢ tsupport φ
  have hs : Function.support (fun z : ℝ × X => φ z.2 * (G z : ℂ)) ⊆ S := by
    intro z hz
    exact ⟨mem_univ _,subset_tsupport _ (fun h => hz (by simp [h]))⟩
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hK : IsCompact (Icc 0 t ×ˢ tsupport φ) := isCompact_Icc.prod φ.hasCompactSupport
  rw [IntegrableOn,Sharp.slab_closed,Measure.restrict_restrict
    (MeasurableSet.univ.prod φ.hasCompactSupport.measurableSet),
    show S ∩ (Icc 0 t ×ˢ (univ : Set X)) = Icc 0 t ×ˢ tsupport φ by
      ext z; simp [S,and_comm]]
  have hh : ContinuousOn (fun z : ℝ × X => φ z.2 * (G z : ℂ)) (Icc 0 t ×ˢ tsupport φ) :=
    (φ.continuous.comp continuous_snd).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (hg.mono (prod_mono (Icc_subset_Icc_right ht.2) (subset_univ _))))
  exact hh.integrableOn_compact hK

theorem test_increment (hf : ContinuousOn F W) (hg : ContinuousOn G W)
    (hd : ∀ r ∈ I, ∀ x, HasDerivWithinAt (fun u => F (u,x)) (G (r,x)) I r)
    (ht : t ∈ I) (φ : Test 2 ℂ) :
    test (fun x => F (t,x) - F (0,x)) φ =
      ∫ r, test (fun x => G (r,x)) φ ∂time t := by
  have he (x : X) : (∫ r, G (r,x) ∂time t) = F (t,x) - F (0,x) := by
    have H (U : ℝ × X → ℝ) (hu : ContinuousOn U W) :
        ContinuousOn (fun r => U (r,x)) (Icc 0 t) :=
      hu.comp (f := fun r => (r,x)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr => ⟨Icc_subset_Icc_right ht.2 hr,trivial⟩)
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (H _ hf)
      (f' := fun r => G (r,x))
      (fun r hr => ((hd r (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hr)) x).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((H _ hg).integrableOn_compact isCompact_Icc))
    rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc] at h
    exact h
  unfold test
  rw [integral_integral_swap (f := fun r x => φ x * (G (r,x) : ℂ)) (test_joint hg ht φ)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [integral_const_mul,integral_complex_ofReal,he])

theorem weak_increment (hf : ContinuousOn F W) (hg : ContinuousOn G W)
    (hd : ∀ r ∈ I, ∀ x, HasDerivWithinAt (fun u => F (u,x)) (G (r,x)) I r)
    (hm : Integrable M (time s)) (hn : ∀ r, 0 ≤ M r)
    (ha : ∀ᵐ r ∂time s, Weak a (fun x => G (r,x)) (M r))
    (hb : (∫ r, M r ∂time s) ≤ B) (ht : t ∈ I) :
    Weak a (fun x => F (t,x) - F (0,x)) B := by
  have hst : time t ≤ time s := Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl
  refine ⟨(integral_nonneg hn).trans hb,(slice_continuous hf ht).sub
    (slice_continuous hf (left_mem_Icc.mpr (ht.1.trans ht.2))),fun φ => ?_⟩
  let k := ‖Hs.ofSchwartz (-a) (schwartz φ)‖
  have hi : Integrable (fun r => test (fun x => G (r,x)) φ) (time t) :=
    (test_joint hg ht φ).integral_prod_left
  rw [test_increment hf hg hd ht]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_ae hi.norm ((hm.mono_measure hst).mul_const k)
    (ae_mono hst (ha.mono fun r hr => hr.bound φ))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ((setIntegral_mono_set hm (Eventually.of_forall hn)
    (Eventually.of_forall (Icc_subset_Icc_right ht.2))).trans hb) (norm_nonneg _)

end Curvature.Optical.CutTrace
