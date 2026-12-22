import Curvature.Optical.Massive.Correction.Increment.Lists
import Curvature.Extension.Ball.Density.Approximation

/-! # Scalar and two-component estimates for fixed jets -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X)
open Sobolev (Gradient)

variable {W : Type*} [NormedAddCommGroup W] {p q r : ℝ≥0∞}
    {f g : X → W} {m : X → ℝ} {a b : ℝ}

structure Bound (p : ℝ≥0∞) (f : X → W) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  ae : AEStronglyMeasurable f volume
  bound : eLpNorm f p volume ≤ ENNReal.ofReal a

namespace Bound

theorem mono (hf : Bound p f a) (h : a ≤ b) : Bound p f b :=
  ⟨hf.nonneg.trans h,hf.ae,hf.bound.trans (ENNReal.ofReal_le_ofReal h)⟩

theorem add (hf : Bound p f a) (hg : Bound p g b) (hp : 1 ≤ p) :
    Bound p (fun x => f x + g x) (a+b) :=
  ⟨add_nonneg hf.nonneg hg.nonneg,hf.ae.add hg.ae,
    (eLpNorm_add_le hf.ae hg.ae hp).trans ((add_le_add hf.bound hg.bound).trans_eq
      (ENNReal.ofReal_add hf.nonneg hg.nonneg).symm)⟩

theorem neg (hf : Bound p f a) : Bound p (fun x => -f x) a :=
  ⟨hf.nonneg,hf.ae.neg,(eLpNorm_neg f p volume).trans_le hf.bound⟩

theorem sum {F : Fin 2 → X → W} (h : ∀ i, Bound p (F i) a) (hp : 1 ≤ p) :
    Bound p (fun x => ∑ i, F i x) (2*a) := by
  simp only [Fin.sum_univ_two,two_mul]
  exact (h 0).add (h 1) hp

theorem smul [NormedSpace ℝ W] [ENNReal.HolderTriple p q r]
    (hm : Bound p m a) (hf : Bound q f b) :
    Bound r (fun x => m x • f x) (a*b) :=
  ⟨mul_nonneg hm.nonneg hf.nonneg,hm.ae.smul hf.ae,
    (eLpNorm_smul_le_mul_eLpNorm hf.ae hm.ae).trans
      ((mul_le_mul' hm.bound hf.bound).trans_eq (ENNReal.ofReal_mul hm.nonneg).symm)⟩

theorem mul [ENNReal.HolderTriple p q r] {n : X → ℝ} (hm : Bound p m a) (hn : Bound q n b) :
    Bound r (fun x => m x * n x) (a*b) := hm.smul hn

theorem operator [InnerProductSpace ℂ W] (hf : Bound p f a) (S : W →L[ℂ] W) :
    Bound p (fun x => S (f x)) (‖S‖ * a) :=
  ⟨mul_nonneg (norm_nonneg _) hf.nonneg,S.continuous.comp_aestronglyMeasurable hf.ae,
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => S.le_opNorm (f x)) p).trans
      ((mul_le_mul_right hf.bound _).trans_eq (ENNReal.ofReal_mul (norm_nonneg _)).symm)⟩

theorem pointwise (hf : AEStronglyMeasurable f volume) (ha : 0 ≤ a)
    (h : ∀ x, ‖f x‖ ≤ a) : Bound ⊤ f a :=
  ⟨ha,hf,eLpNormEssSup_le_of_ae_bound (.of_forall h)⟩

theorem fromLp (hf : MemLp f p volume) (ha : 0 ≤ a) (h : lpNorm f p volume ≤ a) :
    Bound p f a := by
  rw [← toReal_eLpNorm hf.1] at h
  exact ⟨ha,hf.1,(ENNReal.ofReal_toReal hf.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal h)⟩

theorem entry {F : X → Gradient 2 W} (hf : Bound p F a) (i : Fin 2) :
    Bound p (fun x => F x i) a := by
  have hh := (PiLp.continuous_apply 2 (fun _ : Fin 2 => W) i).comp_aestronglyMeasurable hf.ae
  exact ⟨hf.nonneg,hh,(eLpNorm_mono fun x => PiLp.norm_apply_le (F x) i).trans hf.bound⟩

theorem list [NormedSpace ℝ W] {F : X → Gradient 2 W}
    (h : ∀ i, Bound p (fun x => F x i) a) (hp : 1 ≤ p) :
    Bound p F (2*a) := by
  have he := Extension.Ball.Density.eLpNorm_gradient_le_sum (G := F) hp (fun i => (h i).ae)
  rw [Fin.sum_univ_two] at he
  have hm : MemLp F p volume := memLp_piLp_iff.mpr fun i =>
    ⟨(h i).ae,(h i).bound.trans_lt ENNReal.ofReal_lt_top⟩
  rw [two_mul]
  exact ⟨add_nonneg (h 0).nonneg (h 1).nonneg,hm.1,
    he.trans ((add_le_add (h 0).bound (h 1).bound).trans_eq
      (ENNReal.ofReal_add (h 0).nonneg (h 1).nonneg).symm)⟩

end Bound
end Curvature.Optical.Massive.Correction.Increment
