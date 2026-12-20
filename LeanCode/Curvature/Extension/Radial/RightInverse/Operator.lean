import Curvature.Extension.Radial.RightInverse.Matrix
import Curvature.Extension.Radial.RightInverse.Multiplier

/-!
# The translated inverses in the norm of bounded operators

A fixed linear operation acts on the translated cutoff for each of the
six cones. The sum takes values directly in the closed trace-free
correction space. This gives bounds in every translation direction,
including order zero.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Radial
open Weighted Classical Calculus

section Pairs

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def pairOp (L : E →L[ℝ] F) (R : G →L[ℝ] H) : Pair E G →L[ℝ] Pair F H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F H).symm.toContinuousLinearMap.comp
    ((L.prodMap R).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E G).toContinuousLinearMap)

/-- Simultaneous application in the two slots is linear in the two operators. -/
def pairOpL (E F G H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ((E →L[ℝ] F) × (G →L[ℝ] H)) →L[ℝ] Pair E G →L[ℝ] Pair F H :=
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E G).toContinuousLinearMap
  let R := (WithLp.prodContinuousLinearEquiv 2 ℝ F H).symm.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ (Pair E G) (F × H) (Pair F H) R).comp
    (((ContinuousLinearMap.compL ℝ (Pair E G) (E × G) (F × H)).flip L).comp
      (ContinuousLinearMap.prodMapL ℝ E F G H))

theorem pairOp_apply (L : E →L[ℝ] F) (R : G →L[ℝ] H) (u : Pair E G) :
    pairOp L R u = WithLp.toLp 2 (L u.fst, R u.snd) := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
theorem norm_pair_le {a : ℝ} (ha : 0 ≤ a) (u v : Pair E G)
    (h₁ : ‖u.fst‖ ≤ a * ‖v.fst‖) (h₂ : ‖u.snd‖ ≤ a * ‖v.snd‖) :
    ‖u‖ ≤ a * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2 u, mul_pow, WithLp.prod_norm_sq_eq_of_L2 v, mul_add,
    ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (pow_le_pow_left₀ (norm_nonneg _) h₂ _)

end Pairs

namespace RightInverse

/- Fix the inherited structures before elaborating operators between the
two nested Hilbert subspaces. No new norm is introduced. -/
abbrev yAdd : NormedAddCommGroup Y := inferInstance
abbrev xAdd : NormedAddCommGroup Correction := inferInstance
attribute [scoped instance] yAdd xAdd
abbrev ySemi : SeminormedAddCommGroup Y := yAdd.toSeminormedAddCommGroup
abbrev xSemi : SeminormedAddCommGroup Correction := xAdd.toSeminormedAddCommGroup
attribute [scoped instance] ySemi xSemi
abbrev ySpace : NormedSpace ℝ Y := inferInstance
abbrev xSpace : NormedSpace ℝ Correction := inferInstance
attribute [scoped instance] ySpace xSpace
abbrev opGroup (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
abbrev opSpace (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
abbrev CLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F
abbrev QOperator := CLM Y Correction
abbrev yxGroup : NormedAddCommGroup QOperator := opGroup Y Correction
attribute [scoped instance] yxGroup
abbrev yxSemi : SeminormedAddCommGroup QOperator := yxGroup.toSeminormedAddCommGroup
attribute [scoped instance] yxSemi
abbrev yxSpace : NormedSpace ℝ QOperator := opSpace Y Correction
attribute [scoped instance] yxSpace
abbrev yxNorm : Norm QOperator := yxGroup.toNorm
attribute [scoped instance] yxNorm

end RightInverse

open scoped RightInverse

def sourceMultiplier : (X →ᵇ ℝ) →L[ℝ] Y →L[ℝ] Y :=
  (pairOpL (Z ℝ) (Z ℝ) (Z X) (Z X)).comp ((multiplyCLM ℝ).prod (multiplyCLM X))

theorem sourceMultiplier_apply (b : X →ᵇ ℝ) (u : Y) :
    sourceMultiplier b u = WithLp.toLp 2 (multiply b u.fst, multiply b u.snd) := rfl

theorem sourceMultiplier_bound (b : X →ᵇ ℝ) : ‖sourceMultiplier b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  rw [sourceMultiplier_apply]
  exact norm_pair_le (norm_nonneg b) _ u (multiply_norm b u.fst) (multiply_norm b u.snd)

section TranslatedSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def translatedSum (L : Dir → (X →ᵇ ℝ) →L[ℝ] E) (χ : Transition) : X → E :=
  ∑ a, L a ∘ shifted χ a

theorem translatedSum_apply (L : Dir → (X →ᵇ ℝ) →L[ℝ] E) (χ : Transition) (h : X) :
    translatedSum L χ h = ∑ a, L a (shifted χ a h) := by
  rw [translatedSum, Finset.sum_apply]
  rfl

theorem translatedSum_regular (L : Dir → (X →ᵇ ℝ) →L[ℝ] E) (χ : Transition) :
    ContDiff ℝ ∞ (translatedSum L χ) ∧ BoundedJets (translatedSum L χ) univ := by
  have h := BoundedJets.sum Finset.univ (fun a => L a ∘ shifted χ a)
    isOpen_univ (Subset.refl univ)
    (fun a _ => ((L a).contDiff.comp (shifted_smooth χ a)).contDiffOn)
    (fun a _ => bounded_postcomp (L a) (shifted_smooth χ a) (shifted_bounded χ a))
  exact ⟨contDiffOn_univ.mp h.1, h.2⟩

theorem translatedSum_iterated (L : Dir → (X →ᵇ ℝ) →L[ℝ] E) (χ : Transition)
    (h : X) {n : ℕ} (v : Fin n → X) :
    iteratedFDeriv ℝ n (translatedSum L χ) h v =
      ∑ a, L a (iteratedFDeriv ℝ n (shifted χ a) h v) := by
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hc (a : Dir) (_ : a ∈ Finset.univ) : ContDiffAt ℝ n (L a ∘ shifted χ a) h :=
    (((L a).contDiff.comp (shifted_smooth χ a)).of_le hn).contDiffAt
  rw [translatedSum, iteratedFDeriv_sum_apply hc, sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [(L a).iteratedFDeriv_comp_left (shifted_smooth χ a).contDiffAt hn]
  rfl

end TranslatedSum

namespace ScalarBound

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

def matrixPairOp (H : ScalarBound) (a : Dir) : Y →L[ℝ] Classical.P :=
  pairOp (E := Z ℝ) (F := A Sym) (G := Z X) (H := Classical.T Sym)
    (H.scalarMatrix a) (H.vectorMatrix a)

theorem matrixPairOp_snd (H : ScalarBound) (a : Dir) (u : Y) :
    (H.matrixPairOp a u).snd = H.vectorMatrix a u.snd := rfl

theorem matrixPairOp_mem (H : ScalarBound) (a : Dir) (u : Y) :
    H.matrixPairOp a u ∈ correctionSpace := by
  rw [mem_correctionSpace, matrixPairOp_snd]
  exact ae_restrict_of_ae (H.vectorMatrix_trace a u.snd)

def kernelOp (H : ScalarBound) (a : Dir) : RightInverse.QOperator :=
  (H.matrixPairOp a).codRestrict correctionSpace (H.matrixPairOp_mem a)

theorem kernelOp_fst (H : ScalarBound) (a : Dir) (u : Y) :
    (H.kernelOp a u).val.fst = H.scalarMatrix a u.fst := rfl

theorem kernelOp_snd (H : ScalarBound) (a : Dir) (u : Y) :
    (H.kernelOp a u).val.snd = H.vectorMatrix a u.snd := rfl

def weightedKernel (H : ScalarBound) (a : Dir) :
    (X →ᵇ ℝ) →L[ℝ] RightInverse.QOperator :=
  (ContinuousLinearMap.compL ℝ Y Y Correction (H.kernelOp a)).comp sourceMultiplier

theorem weightedKernel_apply (H : ScalarBound) (a : Dir) (b : X →ᵇ ℝ) (u : Y) :
    H.weightedKernel a b u = H.kernelOp a (sourceMultiplier b u) := rfl

def Q (H : ScalarBound) (χ : Transition) : X → RightInverse.QOperator :=
  translatedSum (E := RightInverse.QOperator) H.weightedKernel χ

theorem Q_apply (H : ScalarBound) (χ : Transition) (h : X) (u : Y) :
    H.Q χ h u = ∑ a, H.kernelOp a (sourceMultiplier (shifted χ a h) u) := by
  rw [Q, translatedSum_apply, sum_apply]
  rfl

theorem Q_smooth (H : ScalarBound) (χ : Transition) : ContDiff ℝ ∞ (H.Q χ) :=
  (translatedSum_regular (E := RightInverse.QOperator) H.weightedKernel χ).1

theorem Q_bounded (H : ScalarBound) (χ : Transition) : BoundedJets (H.Q χ) univ :=
  (translatedSum_regular (E := RightInverse.QOperator) H.weightedKernel χ).2

theorem Q_iterated (H : ScalarBound) (χ : Transition) (h : X) {n : ℕ} (v : Fin n → X)
    (u : Y) :
    iteratedFDeriv ℝ n (H.Q χ) h v u =
      ∑ a, H.kernelOp a (sourceMultiplier (iteratedFDeriv ℝ n (shifted χ a) h v) u) := by
  rw [Q, translatedSum_iterated, sum_apply]
  rfl

theorem Q_uniform (H : ScalarBound) (χ : Transition) :
    ∃ C : ℕ → ℝ, ∀ n : ℕ, 0 < C n ∧ ∀ (h : X) (v : Fin n → X) (u : Y),
      ‖iteratedFDeriv ℝ n (H.Q χ) h v u‖ ≤ C n * (∏ i, ‖v i‖) * ‖u‖ := by
  obtain ⟨A, hA⟩ := H.Q_bounded χ
  refine ⟨fun n => max (A n) 1, fun n =>
    ⟨zero_lt_one.trans_le (le_max_right _ _), fun h v u => ?_⟩⟩
  refine ((iteratedFDeriv ℝ n (H.Q χ) h v).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact ((iteratedFDeriv ℝ n (H.Q χ) h).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((hA n h (mem_univ _)).trans (le_max_left _ _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end ScalarBound
end Curvature.Extension.Radial
