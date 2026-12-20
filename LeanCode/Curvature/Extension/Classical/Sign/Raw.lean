import Curvature.Extension.Classical.Sign.Basic
import Curvature.Extension.Classical.Residual.Linear

/-!
# Parity of the algebraic and differential constraint expressions

The derivative is handled via its test action. The matrix calculations
apply also to the smooth representatives of the prescribed data.
-/

open Filter MeasureTheory Set

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

theorem matrixField_neg (f : X → Sym) : matrixField (-f) = -matrixField f := by
  funext x
  exact map_neg entries (f x).val

theorem project_neg (g W : Matrix3) : project g (-W) = -project g W := by
  simp only [project, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_smul]
  abel

theorem metric_sign (z : Correction) (b : P) :
    metric (signCorrection z) (signP b) = metric z b := rfl

theorem joinedK_sign (z : Correction) (b : P) :
    joinedK (signCorrection z) (signP b) =ᵐ[volume] -joinedK z b := by
  filter_upwards [Residual.on_volume (Space.repr_neg b.snd),
    Residual.on_volume (Space.repr_neg z.val.snd)] with x hb hz
  simp only [joinedK, metric_sign, signP_snd, signCorrection_val, matrixField, hb, hz,
    Pi.neg_apply, Submodule.coe_neg, map_neg, ← neg_add, project_neg]

theorem normKsq_neg_at {k k' : X → Matrix3} {x : X} (g : X → Matrix3) (hk : k' x = -k x) :
    normKsq g k' x = normKsq g k x := by
  simp only [normKsq, hk, Matrix.neg_apply, mul_neg, neg_mul, neg_neg]

theorem divergence_neg_at {d : Partial} {k k' : X → Matrix3} {x : X}
    (g : X → Matrix3) (hk : k' x = -k x)
    (hd : ∀ i j l, d i (fun y => k' y j l) x = -d i (fun y => k y j l) x) :
    divergence d g k' x = -divergence d g k x := by
  ext j
  have hsub (a b : ℝ) : -a - -b = -(a - b) := by abel
  simp only [divergence, PiLp.neg_apply, WithLp.ofLp_toLp, hk, Matrix.neg_apply, hd,
    mul_neg, ← neg_add, Finset.sum_neg_distrib, hsub]

theorem weakD_neg {i : Spatial} {f g : X → ℝ} (hf : HasPartial i f)
    (he : g =ᵐ[volume] -f) :
    weakD i g =ᵐ[volume] -weakD i f := by
  have hd := Sobolev.HasWeakDeriv.smul hf (-1)
  simp only [neg_one_smul] at hd
  exact Residual.on_volume (derivative_unique (hd.congr (Residual.on_top he.symm)
    EventuallyEq.rfl))

theorem PhiRaw_sign {z : Correction} {b : P} (hd : WeakConstraintData z b) :
    PhiRaw (signCorrection z) (signP b) =ᵐ[volume] fun x => reversePair (PhiRaw z b x) := by
  have hs := joinedK_sign z b
  have hw : ∀ᵐ x ∂volume, ∀ i j l, weakD i (fun y => joinedK (signCorrection z) (signP b) y j l) x =
      -weakD i (fun y => joinedK z b y j l) x := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun l =>
      weakD_neg (hd.second_partial i j l) ?_
    filter_upwards [hs] with x hx
    rw [hx]
    rfl
  filter_upwards [hs, hw] with x hx hh
  have he : joinedK (signCorrection z) (signP b) x = -joinedK z b x := hx
  simp only [PhiRaw, metric_sign, normKsq_neg_at _ he, divergence_neg_at _ he hh]
  rfl

end Curvature.Extension.Classical
