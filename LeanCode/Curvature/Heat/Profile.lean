import Curvature.Heat.Profile.Basic
import Curvature.Heat.Setting
import Mathlib.Data.Int.Interval

/-!
# Heat integrals on each real Hilbert space

Definition 22.22 (`st:heat-b:profiles`). Integrate first in the
operator norm and use bounded evaluation to identify the resulting
operator on every vector. The real form can be the original one
or the form on the cotangent bundle.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

/-- A common domain for the two real heat calculi. The profile
operator uses only continuity at positive time and contraction. -/
structure Flow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  heat : ℝ → E →L[ℝ] E
  norm_heat_le : ∀ t, ‖heat t‖ ≤ 1
  continuousAt_heat : ∀ {t}, 0 < t → ContinuousAt heat t

namespace Flow
open Profile (mass dilate band)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Flow E) {ρ n : ℝ → ℝ} {N : ℕ}

def heatIntegral (ρ : ℝ → ℝ) (j : ℤ) : E →L[ℝ] E :=
  ∫ s in Time, dilate ρ j s • A.heat s

theorem heat_majorant (ρ : ℝ → ℝ) (j : ℤ) (s : ℝ) :
    ‖dilate ρ j s • A.heat s‖ ≤ |dilate ρ j s| := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (A.norm_heat_le _)

theorem heat_integrable (h : Profile ρ) (j : ℤ) :
    IntegrableOn (fun s => dilate ρ j s • A.heat s) Time := by
  have hc : Continuous (dilate ρ j) :=
    continuous_const.mul (h.smooth.continuous.comp (continuous_const.mul continuous_id))
  have hs : ContinuousOn A.heat Time := fun s hp =>
    (A.continuousAt_heat hp).continuousWithinAt
  exact (h.dilation j).1.abs.mono'
    ((hc.continuousOn.smul hs).aestronglyMeasurable measurableSet_Ioi)
    (.of_forall (A.heat_majorant ρ j))

theorem heatIntegral_le (h : Profile ρ) (j : ℤ) :
    ‖A.heatIntegral ρ j‖ ≤ mass ρ := by
  rw [← (h.dilation j).2]
  exact norm_integral_le_of_norm_le (h.dilation j).1.abs (.of_forall (A.heat_majorant ρ j))

theorem heatIntegral_apply (h : Profile ρ) (j : ℤ) (x : E) :
    IntegrableOn (fun s => dilate ρ j s • A.heat s x) Time ∧
    A.heatIntegral ρ j x = ∫ s in Time, dilate ρ j s • A.heat s x := by
  have hi := A.heat_integrable h j
  exact ⟨(ContinuousLinearMap.apply ℝ E x).integrable_comp hi,
    ContinuousLinearMap.integral_apply hi x⟩

theorem action_le (h : Profile ρ) (j : ℤ) (x : E) :
    (∫ s in Time, ‖dilate ρ j s • A.heat s x‖) ≤ mass ρ * ‖x‖ := by
  rw [← (h.dilation j).2,← integral_mul_const]
  refine integral_mono ((A.heatIntegral_apply h j x).1.norm) ((h.dilation j).1.abs.mul_const _)
    (fun s => ?_)
  exact ((dilate ρ j s • A.heat s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (A.heat_majorant ρ j s) (norm_nonneg _))

def Q (n : ℝ → ℝ) (j : ℤ) := A.heatIntegral n j
def P (n : ℝ → ℝ) (j : ℤ) := A.heatIntegral (band n) j
def through (n : ℝ → ℝ) (j : ℤ) := A.Q n j
def below (n : ℝ → ℝ) (j : ℤ) := A.Q n (j-1)
def fromIndex (n : ℝ → ℝ) (j : ℤ) := 1 - A.Q n (j-1)
def blocks (n : ℝ → ℝ) (a b : ℤ) := ∑ j ∈ Finset.Icc a b, A.P n j

theorem P_eq (h : Moments N n) (j : ℤ) : A.P n j = A.Q n j - A.Q n (j-1) := by
  unfold P Q heatIntegral
  rw [← integral_sub (A.heat_integrable h.profile j) (A.heat_integrable h.profile (j-1))]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Profile.difference,sub_smul]

theorem blocks_eq (h : Moments N n) {a b : ℤ} (hab : a ≤ b) :
    A.blocks n a b = A.Q n b - A.Q n (a-1) := by
  suffices hh : ∀ m : ℕ, A.blocks n a (a+m) = A.Q n (a+m) - A.Q n (a-1) by
    simpa only [show a + ((b-a).toNat : ℤ) = b by omega] using hh (b-a).toNat
  intro m
  unfold blocks
  induction m with
  | zero => simpa using A.P_eq h a
  | succ m ih =>
    have he : Finset.Icc a (a + ((m+1 : ℕ) : ℤ)) =
        insert (a + m + 1) (Finset.Icc a (a+m)) := by
      ext i
      rw [Finset.mem_insert,Finset.mem_Icc,Finset.mem_Icc]
      omega
    rw [he,Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),ih,A.P_eq h,
      add_sub_cancel_right,Nat.cast_succ,← add_assoc]
    abel

theorem blocks_empty (n : ℝ → ℝ) {a b : ℤ} (h : b < a) : A.blocks n a b = 0 := by
  rw [blocks,Finset.Icc_eq_empty_of_lt h,Finset.sum_empty]

def Difference (n : ℝ → ℝ) (j : ℤ) := A.P n j = A.Q n j - A.Q n (j-1)

end Flow

set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

namespace ClosedForm.Conjugation

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {F : ClosedForm H V} (A : F.Conjugation)

def flow : Flow A.ambient.fixed :=
  ⟨A.heat,A.norm_heat_le,fun ht => A.continuousAt_heat ht⟩

end ClosedForm.Conjugation

/-- Fix this pair once, before choosing the leaf or either bundle. -/
structure Profiles where
  N : ℕ
  order : 2 ≤ N
  n : ℝ → ℝ
  moments : Moments N n

namespace Profiles
open Plane
variable (p : Profiles)

theorem exists_order (N : ℕ) (hN : 2 ≤ N) : ∃ p : Profiles, p.N = N := by
  obtain ⟨n,h⟩ := profile_exists N
  exact ⟨⟨N,hN,n,h⟩,rfl⟩

theorem on_bundles (B : BundleData) {c : ℝ} (g : Comparable c) (j : ℤ) :
    (B.realForm g).flow.Difference p.n j ∧
    (B.realForm₁ g).flow.Difference p.n j :=
  ⟨(B.realForm g).flow.P_eq p.moments j,(B.realForm₁ g).flow.P_eq p.moments j⟩

end Profiles
end Curvature.Heat
