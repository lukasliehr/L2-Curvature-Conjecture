import Curvature.Registration.SignedReference.Projection
import Curvature.Registration.UnitAtoms.Family

/-!
# Size bounds for the same retained phases

The two separate second-form suprema in (R2) cost twice the
simultaneous slice budget. The curvature and flux already occur
together in (2). All comparisons use the same signed objects.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration

open Angular (Sphere)
local notation "A" => 𝓡∂ 4
variable {terminal : Bool} {R : UnitSlab terminal}
    {M η C₀ : ℝ} {P : UnitPhase R}

namespace UnitPhase

theorem Bounds.mono (h : P.Bounds M η) (hM : 1 ≤ M) (hη : 0 ≤ η) (hC : M ≤ C₀) :
    P.Bounds C₀ η := by
  refine ⟨?_,fun θ p => (h.lapse θ p).trans (mul_le_mul_of_nonneg_right hC hη),?_⟩
  · intro θ s x v
    have hc := (inv_le_inv₀ ((zero_lt_one.trans_le hM).trans_le hC)
      (zero_lt_one.trans_le hM)).mpr hC
    exact ⟨(mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (h.metric θ s x v).1,
      (h.metric θ s x v).2.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩
  · intro θ p v w
    exact (h.gram θ p v w).trans (by gcongr)

theorem Bounds.phase_bound (h : P.Bounds M η) (hM : 1 ≤ M) (hC : Real.sqrt M ≤ C₀)
    (θ : Sphere) (p : R.M) : P.b θ p ∈ Icc C₀⁻¹ C₀ := by
  obtain ⟨h₁,h₂⟩ := P.b_bounds θ h hM p
  have hc := (Real.sqrt_pos.mpr (zero_lt_one.trans_le hM)).trans_le hC
  exact ⟨(inv_le_comm₀ hc (P.positive θ p)).mpr (h₂.trans hC),h₁.trans hC⟩

theorem derivative_le (P : UnitPhase R) (θ : Sphere) (p : R.M) (i : Slot) :
    |Connection.D A (R.C.e i) (P.u θ) p| ≤ (P.b θ p)⁻¹ := by
  let L := P.L θ p
  have ht : R.g p L (R.C.e 0 p) = -1 := by rw [R.C.e_zero]; exact P.normalized θ p
  have hs : ∑ j : Spatial, R.g p L (R.C.e j.succ p)^2 = 1 := by
    have H := congrArg (R.g p L) (R.C.decompose p L)
    change R.g p L L = _ at H
    rw [show R.g p L L = 0 from P.null θ p, map_sum, Fin.sum_univ_succ] at H
    simp only [map_smul, smul_eq_mul, Connection.sign_zero, Connection.sign_succ, one_mul, ht,
      ← sq] at H
    linarith
  have hb : |R.g p L (R.C.e i p)| ≤ 1 := by
    cases i using Fin.cases with
    | zero => simp [ht]
    | succ i =>
      have hi := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Spatial => R.g p L (R.C.e j.succ p) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact hi.trans_eq hs)
  rw [Connection.D,P.differential,abs_mul,abs_of_pos (inv_pos.mpr (P.positive θ p))]
  exact mul_le_of_le_one_right (inv_pos.mpr (P.positive θ p)).le hb

theorem Bounds.small (h : P.Bounds M η) (hm : 2*M*η ≤ 1/2) (θ : Sphere) (p : R.M) :
    P.b θ p ∈ Icc (2:ℝ)⁻¹ 2 ∧
    (∀ i, |Connection.D A (R.C.e i) (P.u θ) p| ≤ 2) ∧ P.b θ p * R.n p ≤ 3/2 := by
  have hh := abs_le.mp (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h.lapse θ p))
  have hl : (2:ℝ)⁻¹ ≤ P.b θ p := by linarith only [hm,hh.1]
  refine ⟨⟨hl,by linarith only [hm,hh.2]⟩,fun i => (P.derivative_le θ p i).trans ?_,?_⟩
  · exact (inv_le_comm₀ (P.positive θ p) (by norm_num : (0:ℝ) < 2)).mpr hl
  · exact (mul_le_of_le_one_right (P.positive θ p).le (R.cartan.lapse_le p)).trans
      (by linarith only [hm,hh.2])

end UnitPhase

namespace UnitSlab.SignedBounds

variable {ph : Fin 2 → UnitPhase R} (h : R.SignedBounds ph M η)

include h

theorem reference (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) 1) :
    R.ReferenceBounds ph (2*M) η := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have he : 0 ≤ η := hη.1.le
  have hC : M ≤ 2*M := by linarith
  have hc := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC he)
  refine ⟨hM.trans hC,hη,.inr rfl,?_,?_,?_,fun i => (h.phase i).mono hM he hC,
    h.remainder.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (sq_nonneg _)))⟩
  · exact h.curvature_le.trans hc
  · rw [mul_assoc,two_mul,ENNReal.ofReal_add (mul_nonneg hm he) (mul_nonneg hm he)]
    exact add_le_add h.kH1_le h.dkSize_le
  · exact h.lapse_le.trans hc

end UnitSlab.SignedBounds
end Curvature.Registration
