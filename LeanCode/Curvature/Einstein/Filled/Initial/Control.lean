import Curvature.Einstein.EndWaves.Transfer
import Curvature.Einstein.CanonicalSlab.State

/-!
# Reading the weighted initial derivatives

For Lemma 27.54 read the classical multi-indices directly in the
weighted graph. Keep the weight on the derivative through linear
maps, and collect the resulting estimates in the full ordered array.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer.Bound

open Sobolev (axis Gradient S₃ classicalGradient)
open Weighted (MemWeighted MemSobolev weightedNorm unweightedNorm weight degree vol)
open Iteration (Domain size)

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Domain → E}
    {a b : ℝ} {p : ℝ≥0∞}

theorem finite_sum {ι : Type*} [Fintype ι] {g : ι → Domain → ℝ}
    (h : ∀ i, Bound p (g i) a) (hp : 1 ≤ p) :
    Bound p (fun x => ∑ i, g i x) (Fintype.card ι * a) := by
  have hm := memLp_finsetSum' Finset.univ fun i _ => (h i).mem
  have hl := lpNorm_sum_le (s := Finset.univ) (f := g) (fun i _ => (h i).mem) hp
  have hs : ∀ i, lpNorm (g i) p volume ≤ a := by
    intro i
    rw [← toReal_eLpNorm (h i).mem.1]
    exact (h i).le
  rw [show (fun x => ∑ i, g i x) = ∑ i, g i from (funext fun x => (Finset.sum_apply _ _ _).symm)]
  refine ⟨hm,?_⟩
  rw [toReal_eLpNorm hm.1]
  exact hl.trans ((Finset.sum_le_sum (fun i _ => hs i)).trans_eq (by simp))

theorem gradient {G : Domain → Gradient 3 E}
    (h : ∀ i, Bound p (fun x => G x i) a) (hp : 1 ≤ p) : Bound p G (3*a) := by
  have hm : MemLp G p := memLp_piLp_iff.mpr fun i => (h i).mem
  have hs := finite_sum (fun i => (h i).norm) hp
  rw [Fintype.card_fin,Nat.cast_ofNat] at hs
  refine hs.dominate hm.1 fun x => ?_
  refine le_trans ?_ (Real.le_norm_self _)
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [Sobolev.gradient_norm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

variable [NormedSpace ℝ E]

theorem unweighted {m : ℕ} (hf : MemSobolev ⊤ m f) : Bound 2 f (size m f) := by
  have hv := hf.memLp_two
  have hb := Weighted.value_le_unweightedNorm ⊤ m f
  rw [Weighted.vol_top] at hv hb
  exact ⟨hv,ENNReal.toReal_mono hf.2.ne hb⟩

theorem linear [NormedSpace ℝ F] (hf : Bound p f a) (A : E →L[ℝ] F)
    (hb : 0 ≤ b) (hA : ∀ x, ‖A x‖ ≤ b * ‖x‖) : Bound p (A ∘ f) (b*a) := by
  refine (hf.scale hb).dominate (A.continuous.comp_aestronglyMeasurable hf.mem.1) fun x => ?_
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hb]
  exact hA _

theorem spatial [CompleteSpace E] {m : ℕ} {δ : ℝ} {α : Weighted.Index}
    (hf : ContDiff ℝ ∞ f) (hm : MemWeighted ⊤ m δ f)
    (hα : degree α ≤ m) (he : Weighted.exponent δ α = 1) :
    Bound 2 (weight • Mixed.derivs axis α f) (weightedNorm ⊤ m δ f).toReal := by
  have h := Weighted.partial_le_weightedNorm f δ ⊤ hα
  have hs := Weighted.derivative_classical
    ((hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffOn
      (s := (⊤ : Weighted.Region))) hα
  have hv : Weighted.weightedPartial ⊤ δ α f =ᵐ[vol ⊤] weight • Mixed.derivs axis α f := by
    filter_upwards [hs] with x hx
    rw [Weighted.weightedPartial,Weighted.factor,he,Real.rpow_one,hx]
    rfl
  rw [eLpNorm_congr_ae hv,Weighted.vol_top] at h
  have hc := Weighted.weight_smooth.continuous.smul
    (Iteration.Commutator.smooth_jet hf α).continuous
  exact ⟨⟨hc.aestronglyMeasurable,h.trans_lt hm.2⟩,ENNReal.toReal_mono hm.2.ne h⟩

theorem initial_value (hf : ContDiff ℝ ∞ f)
    (hm : MemWeighted ⊤ 2 (-1/2) f) :
    Bound 2 (weight⁻¹ • f) (weightedNorm ⊤ 2 (-1/2) f).toReal := by
  have h := Weighted.partial_le_weightedNorm f (-1/2) ⊤
    (show degree 0 ≤ 2 by simp)
  have he : Weighted.weightedPartial ⊤ (-1/2) 0 f = weight⁻¹ • f := by
    funext x
    simp [Weighted.weightedPartial,Weighted.factor,Weighted.exponent,
      show -(-1/2:ℝ) - 3/2 = -1 by norm_num]
    rw [Real.rpow_neg (Weighted.weight_pos x).le,Real.rpow_one]
  rw [he,Weighted.vol_top] at h
  have hc := (Weighted.weight_smooth.continuous.inv₀
    (fun x => (Weighted.weight_pos x).ne')).smul hf.continuous
  exact ⟨⟨hc.aestronglyMeasurable,h.trans_lt hm.2⟩,ENNReal.toReal_mono hm.2.ne h⟩

end Curvature.Einstein.EndWaves.Transfer.Bound

namespace Curvature.Einstein.EndWaves.Transfer.Bound

open Sobolev (axis S₃ classicalGradient)
open Weighted (MemSobolev weight)
open Iteration (Domain size)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Domain → E} {a b : ℝ}

theorem weighted_six (hf : ContDiff ℝ ∞ f) (hu : Bound 2 f a)
    (hd : Bound 2 (weight • classicalGradient f) b) :
    Bound 6 (weight • f) (S₃ * (b + a)) := by
  letI := FiniteDimensional.complete ℝ E
  have hG : MemLp (classicalGradient f) 2 := hd.mem.mono
    (Sobolev.classicalGradient_continuous (hf.of_le (by simp))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Pi.smul_apply',norm_smul,Real.norm_of_nonneg (Weighted.weight_pos x).le]
        exact le_mul_of_one_le_left (norm_nonneg _) (Weighted.weight_ge_one x))
  obtain ⟨hm,h⟩ := weighted_sobolev hu.mem (classical_weak (hf.of_le (by simp))) hG hd.mem
  refine ⟨hm,?_⟩
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hd.mem.2.ne,hu.mem.2.ne⟩)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal Sobolev.S₃_pos.le,
    ENNReal.toReal_add hd.mem.2.ne hu.mem.2.ne] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (add_le_add hd.le hu.le) Sobolev.S₃_pos.le)

end Curvature.Einstein.EndWaves.Transfer.Bound
