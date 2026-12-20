import Curvature.Extension.Classical.Sign.Raw

/-!
# Reversing the prescribed second form

For `st:classical-extension:low-properties` the smooth data retain
their domain, admissibility and every ball size. The extension is
linear on the smooth data, hence the second slot changes sign in the
seed and in the joined pair.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

theorem unweightedNorm_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : X → E} {s : ℕ} {Ω : Region} (hf : LocalSobolev Ω s f) :
    unweightedNorm Ω s (-f) = unweightedNorm Ω s f := by
  apply congrArg (fun r : ℝ≥0∞ => r ^ (1 / 2 : ℝ))
  apply Finset.sum_congr rfl
  intro α _
  have hw := Sobolev.HasWeakDeriv.smul (hf.partial (mem_indices.mp α.property)) (-1)
  simp only [neg_one_smul] at hw
  have he : derivative Ω α.val (-f) =ᵐ[vol Ω] -derivative Ω α.val f :=
    derivative_unique hw
  rw [eLpNorm_congr_ae he, eLpNorm_neg]

namespace Data

variable (d : Data) (c : Choices)

def reversed : Data where
  domain := d.domain
  contains := d.contains
  g := d.g
  k := -d.k
  g_smooth := d.g_smooth
  k_smooth := d.k_smooth.neg
  positive := d.positive
  trace_zero := by
    intro x hx
    rw [matrixField_neg]
    simp only [metricTrace, Pi.neg_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (d.trace_zero x hx)
  div_zero := by
    intro x hx
    rw [matrixField_neg]
    have hd (i j l : Spatial) : Radial.partial₁ i (fun y => (-matrixField d.k) y j l) x =
        -Radial.partial₁ i (fun y => matrixField d.k y j l) x := by
      simp only [Radial.partial₁, Pi.neg_apply, Matrix.neg_apply, fderiv_fun_neg,
        neg_apply]
    rw [divergence_neg_at (k := matrixField d.k) _ rfl hd, d.div_zero x hx, neg_zero]
  scalar := by
    intro x hx
    rw [matrixField_neg, normKsq_neg_at (k := matrixField d.k) _ rfl, d.scalar x hx]

@[simp] theorem reversed_domain : d.reversed.domain = d.domain := rfl
@[simp] theorem reversed_g : d.reversed.g = d.g := rfl
@[simp] theorem reversed_k : d.reversed.k = -d.k := rfl

@[simp] theorem reversed_reversed : d.reversed.reversed = d := by
  cases d
  simp [reversed]

@[simp] theorem D_reversed (m : ℕ) : d.reversed.D m = d.D m :=
  congrArg (unweightedNorm (B 1) (m + 2) d.perturbation + ·)
    (unweightedNorm_neg (finite_ball_data d.contains d.k_smooth (m + 1)).1)

@[simp] theorem δ_reversed : d.reversed.δ = d.δ := d.D_reversed 0

@[simp] theorem qFree_reversed : d.reversed.qFree c = d.qFree c := rfl

@[simp] theorem kFree_reversed : d.reversed.kFree c = -d.kFree c :=
  map_neg (Ball.extension c.width_range.1) d.k

theorem seedClass_reversed : d.reversed.seedClass c = signP (d.seedClass c) := by
  apply (WithLp.equiv 2 (A Sym × T Sym)).injective
  apply Prod.ext
  · exact Space.ext (Residual.on_top ((d.reversed.seedClass_fst_ae c).trans
      (d.seedClass_fst_ae c).symm))
  · change (d.reversed.seedClass c).snd = -(d.seedClass c).snd
    apply Space.ext
    apply Residual.on_top
    have he := d.reversed.seedClass_snd_ae c
    rw [kFree_reversed] at he
    exact he.trans (((Residual.on_volume (Space.repr_neg _)).trans
      (d.seedClass_snd_ae c).neg).symm)

theorem joinedMetric_reversed (z : Correction) :
    d.reversed.joinedMetric c (signCorrection z) = d.joinedMetric c z := by
  unfold joinedMetric
  rw [seedClass_reversed]
  rfl

theorem joinedSecond_reversed (z : Correction) :
    d.reversed.joinedSecond c (signCorrection z) =ᵐ[volume] -d.joinedSecond c z := by
  unfold joinedSecond
  rw [seedClass_reversed]
  exact joinedK_sign z (d.seedClass c)

end Data

end Curvature.Extension.Classical
