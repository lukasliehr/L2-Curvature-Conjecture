import Curvature.Initial.Annulus.Auxiliary.Geometric.Basic

/-!
# Scalar majorants and the geometric volume

All estimates for `st:initial-defects:aux` compare the original
Borel functions. A pointwise upper bound on the density suffices
to transfer the scalar majorant to metric volume.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (Data)

structure Bound (p : ℝ≥0∞) (f : Ambient → ℝ) (A : ℝ) : Prop where
  continuous : Continuous f
  nonneg : 0 ≤ A
  norm : eLpNorm f p volume ≤ ENNReal.ofReal A

namespace Bound
variable {f g : Ambient → ℝ} {p : ℝ≥0∞} {A B : ℝ}

theorem of_norm {u : Field} (hc : Continuous u) (ha : 0 ≤ A)
    (h : eLpNorm u p volume ≤ ENNReal.ofReal A) : Bound p (fun x => ‖u x‖) A :=
  ⟨hc.norm,ha,(eLpNorm_norm ..).le.trans h⟩

theorem mono (hf : Bound p f A) (h : A ≤ B) : Bound p f B :=
  ⟨hf.continuous,hf.nonneg.trans h,hf.norm.trans (ENNReal.ofReal_le_ofReal h)⟩

theorem add (hf : Bound p f A) (hg : Bound p g B) (hp : 1 ≤ p) :
    Bound p (fun x => f x + g x) (A+B) := by
  refine ⟨hf.continuous.add hg.continuous,add_nonneg hf.nonneg hg.nonneg,?_⟩
  rw [ENNReal.ofReal_add hf.nonneg hg.nonneg]
  exact (eLpNorm_add_le hf.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable hp).trans
    (add_le_add hf.norm hg.norm)

theorem sum {F : Fin 3 → Ambient → ℝ} (h : ∀ i, Bound p (F i) A) (hp : 1 ≤ p) :
    Bound p (fun x => ∑ i, F i x) (3*A) := by
  have ha := (h 0).nonneg
  refine ⟨continuous_finsetSum _ (fun i _ => (h i).continuous),by positivity,?_⟩
  have hh := eLpNorm_sum_le (s := Finset.univ) (μ := volume)
    (fun i _ => (h i).continuous.aestronglyMeasurable) hp
  rw [show (fun x => ∑ i, F i x) = ∑ i, F i by funext x; rw [Finset.sum_apply]]
  refine hh.trans ((Finset.sum_le_sum (fun i _ => (h i).norm)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num)]
  simp

theorem square (h : Bound 4 f A) : Bound 2 (fun x => f x * f x) (A*A) := by
  refine ⟨h.continuous.mul h.continuous,mul_nonneg h.nonneg h.nonneg,?_⟩
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  rw [ENNReal.ofReal_mul h.nonneg]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    h.continuous.aestronglyMeasurable h.continuous.aestronglyMeasurable).trans
      (mul_le_mul' h.norm h.norm)

theorem transfer {a b : Field} (h : Data 1 (1/2) 2 a b) (hf : Bound 2 f A)
    {C : ℝ} (hc : 0 ≤ C) (hg : ∀ x, ‖g x‖ ≤ C*f x) :
    eLpNorm g 2 (Continuity.dV a) ≤ ENNReal.ofReal (4*C*A) := by
  have he : eLpNorm g 2 volume ≤ ENNReal.ofReal (C*A) := by
    refine le_trans (b := eLpNorm (C • f) 2 volume) (eLpNorm_mono fun x =>
      (hg x).trans (le_abs_self _)) ?_
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg hc,ENNReal.ofReal_mul hc]
    exact mul_le_mul_right hf.norm _
  have hs : (4:ℝ≥0∞) ^ (1/2:ℝ≥0∞).toReal ≤ 4 :=
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 4)
      (by norm_num : (1/2:ℝ≥0∞).toReal ≤ 1)).trans_eq (ENNReal.rpow_one _)
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact (eLpNorm_mono_measure g (volume_bound h)).trans
    ((eLpNorm_smul_measure_le _ _ _ _).trans (mul_le_mul' hs he))

end Bound
end Curvature.Initial.Annulus.Auxiliary.Geometric
