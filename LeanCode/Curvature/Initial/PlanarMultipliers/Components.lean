import Curvature.Initial.PlanarMultipliers.First
import Curvature.Extension.Ball.Density.Approximation
import Curvature.Sobolev.Embedding

/-!
# Half-order derivatives of the coefficient and the test

For the second test in `st:fd062-2:multipliers`, the first
multiplier estimate applies in either position of a product.
The supremum of a test is controlled at order 3/2.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.PlanarMultipliers
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sharp.PlaneSobolev (C)
open Horizontal.FourierDerivative (part)
open Sobolev (embeddingConstant)

structure Second (m : Field) : Prop where
  regular : ContDiff ℝ ∞ m
  bounded : MemLp m ⊤ volume
  parts : ∀ i, size (1/2) (part i m) ≠ ⊤

def secondCost (m : Field) :=
  lpNorm m ⊤ volume + ∑ i, (size (1/2) (part i m)).toReal

theorem secondCost_nonneg (m : Field) : 0 ≤ secondCost m :=
  add_nonneg lpNorm_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem second_base (m : Field) : lpNorm m ⊤ volume ≤ secondCost m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

variable {m : Field}

theorem part_bound (i : Fin 2) {v : Horizontal (1/2)} (hv : Represents (part i m) v) :
    ‖v‖ ≤ secondCost m := by
  have he := Finset.single_le_sum (f := fun j => (size (1/2) (part j m)).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  rw [hv.size_eq,toReal_enorm] at he
  exact he.trans (le_add_of_nonneg_left lpNorm_nonneg)

theorem Second.gradient (H : Second m) :
    MemLp (classicalGradient m) 4 volume ∧
    lpNorm (classicalGradient m) 4 volume ≤ C (1/2) * ∑ i, (size (1/2) (part i m)).toReal := by
  choose v hv using fun i => ForcedStrip.Norms.finite_iff.mp (H.parts i)
  have he (i : Fin 2) := fourth le_rfl (hv i)
  have hm : MemLp (classicalGradient m) 4 volume := memLp_piLp_iff.mpr fun i => (he i).1
  refine ⟨hm,?_⟩
  have hh : eLpNorm (classicalGradient m) 4 volume ≤ ∑ i, eLpNorm (part i m) 4 volume :=
    Extension.Ball.Density.eLpNorm_gradient_le_sum (by norm_num) (fun i => (he i).1.1)
  have hh' := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => (he i).1.2.ne) hh
  rw [toReal_eLpNorm hm.1,ENNReal.toReal_sum (fun i _ => (he i).1.2.ne)] at hh'
  rw [Finset.mul_sum]
  refine hh'.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [toReal_eLpNorm (he i).1.1,(hv i).size_eq,toReal_enorm]
  exact (he i).2

theorem Second.first (H : Second m) : First m :=
  ⟨H.regular.of_le (by simp),H.bounded,H.gradient.1⟩

theorem Second.cost (H : Second m) : firstCost m ≤ (1 + C (1/2)) * secondCost m := by
  have hp := mul_nonneg four_pos.le (show 0 ≤ lpNorm m ⊤ volume from lpNorm_nonneg)
  have hs : 0 ≤ ∑ i, (size (1/2) (part i m)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  unfold firstCost secondCost
  linarith [H.gradient.2]

theorem test_part (φ : Core) (i : Fin 2) :
    ∃ v : Horizontal (1/2), Represents (part i (⇑φ)) v ∧ ‖v‖ ≤ ‖testMap (3/2) φ‖ := by
  rw [← show (3/2:ℝ)-1 = 1/2 by norm_num]
  refine ⟨Horizontal.FourierDerivative.derivative (3/2) i (testMap (3/2) φ),?_,?_⟩
  · have hh : ⇑(Sobolev.testD [axis i] φ) = part i (⇑φ) :=
      (Sobolev.directional_testD φ [axis i]).symm
    rw [← hh]
    change Represents _ (Horizontal.FourierDerivative.derivative _ _ (Hs.ofSchwartz _ (schwartz φ)))
    rw [Horizontal.FourierDerivative.test]
    have he : Sobolev.schwartzD [axis i] (schwartz φ) = schwartz (Sobolev.testD [axis i] φ) := by
      ext y
      rw [Sobolev.schwartzD_coe]
      exact congrFun (Sobolev.directional_testD φ [axis i]) y
    rw [he]
    exact core_rep _ _
  · exact ((Horizontal.FourierDerivative.derivative (3/2) i).le_of_opNorm_le
      (Horizontal.FourierDerivative.norm_le _ _) _).trans_eq (one_mul _)

theorem test_second (φ : Core) : Second (⇑φ) :=
  ⟨φ.contDiff,φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport,
    fun i => ForcedStrip.Norms.finite_iff.mpr ((test_part φ i).imp fun _ h => h.1)⟩

def embed := (embeddingConstant 2 (3/2)).toReal

theorem test_sup (φ : Core) : lpNorm (⇑φ) ⊤ volume ≤ embed * ‖testMap (3/2) φ‖ := by
  have hs : ((2:ℕ):ℝ) / 2 < 3/2 := by norm_num
  have he := Hs.representative_unique hs (testMap (3/2) φ) φ.contDiff.continuous
    (physical (by norm_num) (core_rep (3/2) φ)).symm
  apply (ENNReal.ofReal_le_ofReal_iff (by unfold embed; positivity)).mp
  rw [ofReal_lpNorm (test_second φ).bounded,← Sobolev.continuous_sup_eq_eLpNorm φ.contDiff.continuous]
  refine iSup_le fun x => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((congrArg norm (congrFun he x)).trans_le
    (Hs.representative_bound hs _ _))

theorem test_cost (φ : Core) : secondCost (⇑φ) ≤ (embed + 2) * ‖testMap (3/2) φ‖ := by
  unfold secondCost
  rw [add_mul]
  refine add_le_add (test_sup φ) ?_
  have hi (i : Fin 2) : (size (1/2) (part i (⇑φ))).toReal ≤ ‖testMap (3/2) φ‖ := by
    obtain ⟨_,hv,he⟩ := test_part φ i
    rwa [hv.size_eq,toReal_enorm]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i

end Curvature.Initial.PlanarMultipliers
