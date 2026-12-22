import Curvature.Initial.ShellIntegration.Data

/-!
# Freezing a Borel amplitude at a fine partition

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). The
partition is only Borel. An angular L² increment estimate bounds
the actual remainder for every direction, including centers whose
weight is zero. The operator identity uses the partition at the
chosen width and introduces no spectral derivative of the weights.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


variable {C : ℝ} {h : Width} (Q : Fine C h) {d : Amplitude}

def frozen (d : Amplitude) (z : Space × Sphere) :=
  ∑ i : Q.Z, Q.eta.weight i z.2 • d (z.1,i.val)

def remainder (d : Amplitude) : Amplitude := fun z => d z - frozen Q d z

theorem frozen_bounded (hd : Bounded d) : Bounded (frozen Q d) := by
  obtain ⟨B,hB,hb⟩ := hd.bound
  refine ⟨Finset.measurable_fun_sum _ fun i _ =>
    ((Q.eta.borel i).comp measurable_snd).smul (hd.measurable.comp
      (measurable_fst.prodMk measurable_const)),B,hB,fun z => ?_⟩
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ i, Q.eta.weight i z.2 * B := Finset.sum_le_sum fun i _ => by
      rw [norm_smul_of_nonneg (Q.eta.nonneg i z.2)]
      exact mul_le_mul_of_nonneg_left (hb _) (Q.eta.nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul,Q.eta.unity,one_mul]

theorem remainder_bounded (hd : Bounded d) : Bounded (remainder Q d) := by
  obtain ⟨B,hB,hb⟩ := hd.bound
  obtain ⟨K,hK,hk⟩ := (frozen_bounded Q hd).bound
  exact ⟨hd.measurable.sub (frozen_bounded Q hd).measurable,B+K,add_nonneg hB hK,
    fun z => (norm_sub_le ..).trans (add_le_add (hb _) (hk _))⟩

theorem remainder_slice (d : Amplitude) (w : Sphere) :
    (fun x => remainder Q d (x,w)) =
      ∑ i : Q.Z, Q.eta.weight i w • (fun x => d (x,w) - d (x,i.val)) := by
  funext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
    Q.eta.unity,one_smul,remainder,frozen]

theorem remainder_difference (hd : Bounded d) {L : ℝ} (hL : 0 ≤ L)
    (hi : ∀ w ν : Sphere, eLpNorm (fun x => d (x,w) - d (x,ν)) 2 volume ≤
      ENNReal.ofReal (L * dist w ν)) (w : Sphere) :
    eLpNorm (fun x => remainder Q d (x,w)) 2 volume ≤ ENNReal.ofReal (L * C * h.val) := by
  have hm (ν : Sphere) : Measurable (fun x => d (x,ν)) :=
    hd.measurable.comp (measurable_id.prodMk measurable_const)

  rw [remainder_slice]
  refine (eLpNorm_sum_le (fun i _ => ((hm w).sub (hm i.val)).aestronglyMeasurable.const_smul
    (Q.eta.weight i w)) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  calc
    _ ≤ ∑ i, ENNReal.ofReal (Q.eta.weight i w) * ENNReal.ofReal (L * C * h.val) :=
      Finset.sum_le_sum fun i _ => by
        rw [eLpNorm_const_smul,Real.enorm_of_nonneg (Q.eta.nonneg i w)]
        by_cases hz : Q.eta.weight i w = 0
        · simp [hz]
        have he : dist w i.val ≤ C * h.val :=
          mem_closedBall.mp (Q.eta.support i (subset_tsupport _ hz))
        exact mul_le_mul_right ((hi w i.val).trans
          (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hL))) _
    _ = _ := by
      rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => Q.eta.nonneg i w),
        Q.eta.unity,ENNReal.ofReal_one,one_mul]

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
open ScalarAssembly (Symbol)
open Bounds (kernel)

def frozenOutput (d : Amplitude) (f : D) (x : Space) :=
  ∑ i : Q.Z, d (x,i.val) * a.M σ (Q.eta.cut i f) x

theorem split (hd : Bounded d) (f : D) (x : Space) :
    a.T σ hd f x = a.T σ (remainder_bounded Q hd) f x + frozenOutput Q a σ d f x := by
  let k := fun i : Q.Z => kernel (p u σ) Symbol.one.value (Q.eta.cut i f).val x
  have hv := (a.signed σ).smooth.continuous.measurable
  have hk (i : Q.Z) : Integrable (k i) volume :=
    Bounds.section_integrable hv Symbol.one.bounded _ x
  have hf : frozenOutput Q a σ d f x =
      normalization • ∫ ξ, ∑ i : Q.Z, d (x,i.val) * k i ξ := by
    rw [integral_finsetSum _ (fun i _ => (hk i).const_mul _),Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change d (x,i.val) * (normalization • ∫ ξ, k i ξ) = _
    rw [integral_const_mul,mul_smul_comm]
  rw [hf]
  change normalization • (∫ ξ, kernel (p u σ) d f.val x ξ) =
    normalization • (∫ ξ, kernel (p u σ) (remainder Q d) f.val x ξ) + _
  rw [← smul_add,← integral_add (Bounds.section_integrable hv (remainder_bounded Q hd) f x)
    (integrable_finsetSum _ fun i _ => (hk i).const_mul (d (x,i.val)))]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => Q.eta.cut_ae i f),Measure.ae_ne volume (0:Space)]
    with ξ he hz
  simp only [k,kernel,if_neg hz,he,ScalarAssembly.angular,Symbol.one,smul_eq_mul,
    remainder,frozen,Complex.real_smul,mul_one,mul_sub,Finset.mul_sum]
  rw [← sub_eq_iff_eq_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end Curvature.Initial.ShellIntegration
