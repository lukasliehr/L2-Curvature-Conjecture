import Curvature.Initial.IncomingMultipliers.Formula

/-!
# Chain rule and the first planar test

Lemma 53.22 (`st:fd067-2:incoming`). The derivative of any
smooth function of the state is another sum of the same traces
times smooth coefficients. The fourth-power estimate for this
derivative gives the first planar test, also for the coefficients
of each differentiated expression.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def along (i : Fin 2) (m : Scalar) (y : Plane) := fderiv ℝ m y (axis i)

theorem part_embed {m : Scalar} (hm : ContDiff ℝ ∞ m) (i : Fin 2) :
    part i (embed m) = embed (along i m) := by
  funext y
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp y
    (hm.differentiable (by simp) y).hasFDerivAt).fderiv (axis i)

theorem scale_bound {m : Scalar} (hm : ContDiff ℝ ∞ m) {K : ℝ} (hk : 0 ≤ K)
    (hs : ∀ y, |m y| ≤ K) :
    MemLp (embed m) ⊤ volume ∧ lpNorm (embed m) ⊤ volume ≤ K := by
  have hc : Continuous (embed m) := Complex.continuous_ofReal.comp hm.continuous
  have hh (y) : ‖embed m y‖ ≤ K := (Complex.norm_real _).trans_le (hs y)
  have he : eLpNorm (embed m) ⊤ volume ≤ ENNReal.ofReal K := by
    rw [← Sobolev.continuous_sup_eq_eLpNorm hc]
    exact iSup_le fun y => (ofReal_norm _).ge.trans (ENNReal.ofReal_le_ofReal (hh y))
  have hb : MemLp (embed m) ⊤ volume := ⟨hc.aestronglyMeasurable,he.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hb,(ENNReal.ofReal_le_ofReal_iff hk).mp (by rwa [ofReal_lpNorm hb])⟩

private theorem gradient_four {m : Scalar} (hm : ContDiff ℝ ∞ m) (K : Fin 2 → ℝ)
    (hk : ∀ i, 0 ≤ K i)
    (hb : ∀ i, eLpNorm (embed (along i m)) 4 volume ≤ ENNReal.ofReal (K i)) :
    MemLp (classicalGradient (embed m)) 4 volume ∧
    lpNorm (classicalGradient (embed m)) 4 volume ≤ ∑ i, K i := by
  have hc : Continuous (classicalGradient (embed m)) :=
    Sobolev.classicalGradient_continuous
      ((Complex.ofRealCLM.contDiff.comp hm).of_le (by simp))
  have hh : eLpNorm (classicalGradient (embed m)) 4 volume ≤ ENNReal.ofReal (∑ i, K i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hk i)]
    refine (Extension.Ball.Density.eLpNorm_gradient_le_sum (by norm_num)
      (fun i => ((PiLp.continuous_apply 2 _ i).comp hc).aestronglyMeasurable)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    change eLpNorm (part i (embed m)) 4 volume ≤ _
    rw [part_embed hm]
    exact hb i
  have he : MemLp (classicalGradient (embed m)) 4 volume :=
    ⟨hc.aestronglyMeasurable,hh.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨he,(ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hk i)).mp
    (by rwa [ofReal_lpNorm he])⟩

variable {ι : Type} {P : Samples ι} {F : State → ℝ} {f : ι → Scalar}

def Generated (P : Samples ι) : Prop :=
  ∀ (i : Fin 2) (a : Coordinate),
    Formula P (fun s => along i (fun y => P.z s y a))

private theorem expand (v : State) : v = ∑ a, v a • Pi.single a (1:ℝ) := by
  funext b
  rw [Finset.sum_apply,Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  simp

namespace Generated
variable (h : Generated P)
include h

theorem chain (hF : Smooth P F) (i : Fin 2) :
    Formula P (fun s => along i (fun y => F (P.z s y))) := by
  let m := fun a s => along i (fun y => P.z s y a)
  have he : (fun s => along i (fun y => F (P.z s y))) =
      fun s y => ∑ a, fderiv ℝ F (P.z s y) (Pi.single a 1) * m a s y := by
    funext s y
    have hz := ((P.regular s).differentiable (by simp) y).hasFDerivAt
    have hf := ((hF _ (P.range s y)).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (F ∘ P.z s) y (axis i) = _
    rw [(hf.comp y hz).fderiv,ContinuousLinearMap.comp_apply,expand (fderiv ℝ (P.z s) y (axis i)),map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : m a s y = fderiv ℝ (P.z s) y (axis i) a :=
      DFunLike.congr_fun (((ContinuousLinearMap.proj a : State →L[ℝ] ℝ).hasFDerivAt.comp y
        hz).fderiv) (axis i)
    rw [map_smul,smul_eq_mul,ha,mul_comm]
  rw [he]
  exact Formula.sum fun a => Formula.mul (hF.entry a) (h i a)

theorem first (hF : Smooth P F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, Nonempty (Action (embed (fun y => F (P.z s y))) (1/2) B) := by
  obtain ⟨A,hA,hb⟩ := hF.sup
  choose K hK hd using fun i => (h.chain hF i).fourth
  have hk : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  have hp := zero_le_one.trans PlanarMultipliers.constant_one
  refine ⟨PlanarMultipliers.constant * (A + ∑ i, K i),by positivity,fun s => ?_⟩
  obtain ⟨hm,hs⟩ := scale_bound (hF.comp s) hA (hb s)
  obtain ⟨hg,hu⟩ := gradient_four (hF.comp s) K hK fun i => (hd i s).2.trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hK i) (P.small s)))
  have ht : PlanarMultipliers.First (embed (fun y => F (P.z s y))) :=
    ⟨(Complex.ofRealCLM.contDiff.comp (hF.comp s)).of_le (by simp),hm,hg⟩
  obtain ⟨L⟩ := PlanarMultipliers.first ht (by norm_num : |(1:ℝ)/2| ≤ 1)
  exact L.enlarge (mul_le_mul_of_nonneg_left (add_le_add hs hu) hp)

theorem half (hf : Formula P f) : Half P f := by
  induction hf with
  | trace ht => exact ht
  | sum _ ih => exact Half.sum ih
  | mul hF _ ih =>
    obtain ⟨K,hK,ha⟩ := h.first hF
    exact Half.multiply ih hK ha

end Generated
end Curvature.Initial.IncomingMultipliers
