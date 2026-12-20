import Curvature.Extension.Radial.RealConvolution
import Curvature.Extension.Radial.RightInverse.Operator
import Curvature.Extension.Radial.RightInverse.Exterior

/-!
# Integral representatives of the inverse and all its derivatives

Both matrix representatives are the stated sums of convolutions. Each
derivative has the same formula with the differentiated scalar multiplier.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Radial
open Weighted Classical Calculus
open scoped RightInverse

def Q (χ : Transition) : X → RightInverse.QOperator := scalarBound.Q χ

theorem Q_smooth (χ : Transition) : ContDiff ℝ ∞ (Q χ) := scalarBound.Q_smooth χ

theorem Q_bounded (χ : Transition) : BoundedJets (Q χ) univ := scalarBound.Q_bounded χ

theorem Q_uniform (χ : Transition) :
    ∃ C : ℕ → ℝ, ∀ n : ℕ, 0 < C n ∧ ∀ (h : X) (v : Fin n → X) (u : Y),
      ‖iteratedFDeriv ℝ n (Q χ) h v u‖ ≤ C n * (∏ i, ‖v i‖) * ‖u‖ :=
  scalarBound.Q_uniform χ

def weightedSum (b : Dir → X →ᵇ ℝ) (u : Y) : Correction :=
  ∑ a, scalarBound.kernelOp a (sourceMultiplier (b a) u)

theorem Q_apply (χ : Transition) (h : X) (u : Y) :
    Q χ h u = weightedSum (fun a => shifted χ a h) u := scalarBound.Q_apply χ h u

theorem Q_iterated (χ : Transition) (h : X) {n : ℕ} (v : Fin n → X) (u : Y) :
    iteratedFDeriv ℝ n (Q χ) h v u =
      weightedSum (fun a => iteratedFDeriv ℝ n (shifted χ a) h v) u :=
  scalarBound.Q_iterated χ h v u

theorem weightedSum_fst (b : Dir → X →ᵇ ℝ) (u : Y) :
    (weightedSum b u).val.fst =
      ∑ a, scalarBound.scalarMatrix a (multiply (b a) u.fst) := by
  let L : Correction →L[ℝ] A Sym :=
    (WithLp.fstL 2 ℝ (A Sym) (Classical.T Sym)).comp correctionSpace.subtypeL
  change L (weightedSum b u) = _
  rw [weightedSum, map_sum]
  rfl

theorem weightedSum_snd (b : Dir → X →ᵇ ℝ) (u : Y) :
    (weightedSum b u).val.snd =
      ∑ a, scalarBound.vectorMatrix a (multiply (b a) u.snd) := by
  let L : Correction →L[ℝ] Classical.T Sym :=
    (WithLp.sndL 2 ℝ (A Sym) (Classical.T Sym)).comp correctionSpace.subtypeL
  change L (weightedSum b u) = _
  rw [weightedSum, map_sum]
  rfl

private theorem matrix_sum_repr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {s : ℕ} {ν : ℝ} (K : Dir → X → E →ₗ[ℝ] Matrix3)
    (b : Dir → X →ᵇ ℝ) (u : Z E) (L : Dir → Z E →L[ℝ] Ordered Sym s ν)
    (hL : ∀ a f i j, (fun x => matrixField (L a f).repr x i j) =ᵐ[volume]
       fun x => ∫ y, K a (x - y) (f.repr y) i j) :
    matrixField (∑ a, L a (multiply (b a) u)).repr =ᵐ[volume] kernelSum K b u.repr := by
  let V := fun a => L a (multiply (b a) u)
  have he (a : Dir) (i j : Spatial) :
      (fun x => matrixField (V a).repr x i j) =ᵐ[volume]
        fun x => ∫ y, K a (x - y) (b a y • u.repr y) i j := by
    refine (hL a _ i j).trans (.of_forall fun x => ?_)
    apply integral_congr_ae
    filter_upwards [multiply_repr (b a) u] with y hy
    rw [hy]
  filter_upwards [repr_sum Finset.univ V, ae_all_iff.mpr fun a => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr (he a i)] with x hx h
  change matrixField (∑ a, V a).repr x = _
  rw [matrixField, hx, Submodule.coe_sum, map_sum]
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply, kernelSum, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => h a i j

theorem weightedSum_repr (b : Dir → X →ᵇ ℝ) (u : Y) :
    matrixField (weightedSum b u).val.fst.repr =ᵐ[volume] kernelSum K₂ b u.fst.repr ∧
    matrixField (weightedSum b u).val.snd.repr =ᵐ[volume] kernelSum K₁ b u.snd.repr := by
  rw [weightedSum_fst, weightedSum_snd]
  exact ⟨matrix_sum_repr _ _ _ _ scalarBound.scalarMatrix_repr,
    matrix_sum_repr _ _ _ _ scalarBound.vectorMatrix_repr⟩

theorem Q_repr (χ : Transition) (h : X) (u : Y) :
    matrixField (Q χ h u).val.fst.repr =ᵐ[volume] raw K₂ χ h u.fst.repr ∧
    matrixField (Q χ h u).val.snd.repr =ᵐ[volume] raw K₁ χ h u.snd.repr := by
  rw [Q_apply]
  exact weightedSum_repr _ _

theorem Q_iterated_repr (χ : Transition) (h : X) {n : ℕ} (v : Fin n → X) (u : Y) :
    let b := fun a => iteratedFDeriv ℝ n (shifted χ a) h v
    let z := iteratedFDeriv ℝ n (Q χ) h v u
    matrixField z.val.fst.repr =ᵐ[volume] kernelSum K₂ b u.fst.repr ∧
      matrixField z.val.snd.repr =ᵐ[volume] kernelSum K₁ b u.snd.repr := by
  rw [Q_iterated]
  exact weightedSum_repr _ _

private theorem matrix_congr {f g : X → Sym}
    (h : matrixField f =ᵐ[volume] matrixField g) : f =ᵐ[volume] g := by
  filter_upwards [h] with x hx
  exact Subtype.ext (entries.injective hx)

theorem Q_translate (χ : Transition) (h : X) (u : Y) :
    translate h (Q χ 0 u).val.fst.repr =ᵐ[volume] (Q χ h (translateY h u)).val.fst.repr ∧
    translate h (Q χ 0 u).val.snd.repr =ᵐ[volume] (Q χ h (translateY h u)).val.snd.repr := by
  obtain ⟨hs, hk⟩ := Q_repr χ 0 u
  obtain ⟨hs', hk'⟩ := Q_repr χ h (translateY h u)
  have hm := (measurePreserving_add_right volume h).quasiMeasurePreserving
  constructor
  · apply matrix_congr
    refine (hm.ae_eq_comp hs).trans (EventuallyEq.trans ?_ hs'.symm)
    change translate h (raw K₂ χ 0 u.fst.repr) =ᵐ[volume] _
    rw [raw_translate, raw, raw, kernelSum_congr _ _ (translateY_fst h u)]
  · apply matrix_congr
    refine (hm.ae_eq_comp hk).trans (EventuallyEq.trans ?_ hk'.symm)
    change translate h (raw K₁ χ 0 u.snd.repr) =ᵐ[volume] _
    rw [raw_translate, raw, raw, kernelSum_congr _ _ (translateY_snd h u)]

theorem Q_exterior (χ : Transition) {u : Y} (hu : ExteriorSource u) :
    ExteriorCorrection (Q χ 0 u) := by
  obtain ⟨hs, hk⟩ := Q_repr χ 0 u
  constructor
  · filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem (s := innerBall)
      measurableSet_ball] with x he hx
    apply Subtype.ext
    apply entries.injective
    exact (he.trans (raw_exterior K₂ K₂_off χ hu.1 hx)).trans (map_zero entries).symm
  · filter_upwards [ae_restrict_of_ae hk, ae_restrict_mem (s := innerBall)
      measurableSet_ball] with x he hx
    apply Subtype.ext
    apply entries.injective
    exact (he.trans (raw_exterior K₁ K₁_off χ hu.2 hx)).trans (map_zero entries).symm

end Curvature.Extension.Radial
