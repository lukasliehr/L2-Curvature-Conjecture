import Curvature.Einstein.EuclideanNorms
import Curvature.Einstein.State.Basic
import Curvature.Einstein.WeightedSobolev

/-!
# Finite Lebesgue estimates used by the weighted transfer

The numerical bounds are real, and the same assertion carries
measurability and finiteness. This permits additions with zero data
and avoids any implicit conversion of infinite norms to zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Iteration (Domain size)

structure Bound (q : ℝ≥0∞) {E : Type*} [NormedAddCommGroup E] (f : Domain → E) (M : ℝ) : Prop where
  mem : MemLp f q volume
  le : (eLpNorm f q volume).toReal ≤ M

namespace Bound
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Domain → E}
    {g : Domain → F} {a b c : ℝ} {p q r : ℝ≥0∞}

theorem exact_norm (hf : MemLp f p volume) : Bound p f (eLpNorm f p volume).toReal := ⟨hf,le_rfl⟩

theorem nonneg (h : Bound p f a) : 0 ≤ a := ENNReal.toReal_nonneg.trans h.le

theorem mono (h : Bound p f a) (ha : a ≤ b) : Bound p f b := ⟨h.mem,h.le.trans ha⟩

theorem enorm (h : Bound p f a) : eLpNorm f p volume ≤ ENNReal.ofReal a :=
  (ENNReal.le_ofReal_iff_toReal_le h.mem.2.ne h.nonneg).mpr h.le

theorem of_enorm (hm : AEStronglyMeasurable f volume) (ha : 0 ≤ a)
    (h : eLpNorm f p volume ≤ ENNReal.ofReal a) : Bound p f a :=
  ⟨⟨hm,h.trans_lt ENNReal.ofReal_lt_top⟩,ENNReal.toReal_le_of_le_ofReal ha h⟩

theorem norm (h : Bound p f a) : Bound p (fun x => ‖f x‖) a :=
  ⟨h.mem.norm,by rw [eLpNorm_norm]; exact h.le⟩

theorem estimate (h : Bound p f a) (hle : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    (eLpNorm g p volume).toReal ≤ a :=
  (ENNReal.toReal_mono h.mem.2.ne (eLpNorm_mono hle)).trans h.le

theorem dominate (h : Bound p f a) (hm : AEStronglyMeasurable g volume)
    (hle : ∀ x, ‖g x‖ ≤ ‖f x‖) : Bound p g a :=
  ⟨h.mem.mono hm (.of_forall hle),h.estimate hle⟩

theorem add {v : Domain → E} (h : Bound p f a) (hv : Bound p v b) (hp : 1 ≤ p) :
    Bound p (f+v) (a+b) := by
  refine ⟨h.mem.add hv.mem,?_⟩
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.mem.2.ne,hv.mem.2.ne⟩)
    (eLpNorm_add_le h.mem.1 hv.mem.1 hp)
  rw [ENNReal.toReal_add h.mem.2.ne hv.mem.2.ne] at he
  exact he.trans (add_le_add h.le hv.le)

theorem scale [NormedSpace ℝ E] (h : Bound p f a) (hc : 0 ≤ c) :
    Bound p (c • f) (c * a) := by
  refine ⟨h.mem.const_smul c,?_⟩
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h.le hc

theorem mul {f g : Domain → ℝ} (hf : Bound p f a) (hg : Bound q g b)
    (r : ℝ≥0∞) [ENNReal.HolderTriple p q r] :
    Bound r (fun x => f x * g x) (a*b) := by
  have hm : MemLp (f • g) r volume := hg.mem.smul hf.mem
  refine ⟨hm,?_⟩
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.mem.2.ne hg.mem.2.ne)
    (eLpNorm_smul_le_mul_eLpNorm (r := r) hg.mem.1 hf.mem.1)
  rw [ENNReal.toReal_mul] at he
  exact he.trans (mul_le_mul hf.le hg.le ENNReal.toReal_nonneg hf.nonneg)

theorem six_three [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hm : Weighted.MemSobolev ⊤ 1 f) (ha : size 1 f ≤ a) :
    Bound 6 f (Weighted.euclideanConstant.toReal*a) ∧
    Bound 3 f (Weighted.euclideanConstant.toReal*a) := by
  letI := FiniteDimensional.complete ℝ E
  have h (q) (hq : eLpNorm f q volume ≤ Weighted.euclideanConstant *
      Weighted.unweightedNorm ⊤ 1 f) : Bound q f (Weighted.euclideanConstant.toReal*a) := by
    have hh := ENNReal.mul_lt_top Weighted.euclideanConstant_finite hm.2
    have ht := ENNReal.toReal_mono hh.ne hq
    rw [ENNReal.toReal_mul] at ht
    exact ⟨⟨by simpa only [Weighted.vol_top] using hm.1.localL2.aestronglyMeasurable,
      hq.trans_lt hh⟩,ht.trans (mul_le_mul_of_nonneg_left ha ENNReal.toReal_nonneg)⟩
  exact ⟨h 6 hm.six_three.1,h 3 hm.six_three.2⟩

end Bound
end Curvature.Einstein.EndWaves.Transfer
