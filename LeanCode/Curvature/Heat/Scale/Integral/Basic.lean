import Curvature.Heat.Scale.Power
import Curvature.Interpolation.Constant

/-!
# Truncations of the scalar resolvent integral

Part 8, `st:fm062-1:scale`. Index the compact intervals by the
integers n + 2. Integrability is in the supremum norm, so the
calculus and all operator pairings commute with the integral.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Heat.Scale

open Interpolation (kernel c)

def cut (n : ℕ) : Set ℝ := Icc ((n:ℝ)+2)⁻¹ ((n:ℝ)+2)

theorem cut_pos (n : ℕ) : cut n ⊆ Ioi 0 := fun _ h =>
  (by positivity : 0 < ((n:ℝ)+2)⁻¹).trans_le h.1

theorem cut_mono : Monotone cut := by
  intro n m h
  have hh : (n:ℝ)+2 ≤ (m:ℝ)+2 := by gcongr
  exact Icc_subset_Icc (inv_anti₀ (by positivity) hh) hh

theorem iUnion_cut : ⋃ n, cut n = Ioi 0 := by
  refine Subset.antisymm (iUnion_subset cut_pos) fun t ht => ?_
  have hp : 0 < t := ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max t⁻¹ t)
  refine mem_iUnion.mpr ⟨n,?_,?_⟩
  · rw [inv_le_comm₀ (by positivity) hp]
    linarith [(max_lt_iff.mp hn).1]
  · linarith [(max_lt_iff.mp hn).2]

theorem cut_measurable (n : ℕ) : MeasurableSet (cut n) := measurableSet_Icc

def integrand (s t : ℝ) : C(Y,ℝ) :=
  if ht : 0 < t then
    ⟨fun y => t ^ (1-2*s) / ((y:ℝ)+t^2),
      continuous_const.div (continuous_subtype_val.add continuous_const)
        (fun y => (add_pos_of_nonneg_of_pos y.property.1 (sq_pos_of_pos ht)).ne')⟩
  else 0

theorem integrand_apply (s : ℝ) {t : ℝ} (ht : 0 < t) (y : Y) :
    integrand s t y = t ^ (1-2*s) / ((y:ℝ)+t^2) := by
  simp [integrand,ht]

theorem continuous_integrand (s : ℝ) : ContinuousOn (integrand s) (Ioi 0) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  let V := Ioi (0:ℝ) ×ˢ (univ : Set Y)
  have hc : ContinuousOn (fun z : ℝ × Y => z.1 ^ (1-2*s)) V :=
    continuousOn_fst.rpow_const (fun _ hz => .inl (ne_of_gt hz.1))
  have hd : ContinuousOn (fun z : ℝ × Y => (z.2:ℝ)+z.1^2) V :=
    ((continuous_subtype_val.comp continuous_snd).add (continuous_fst.pow 2)).continuousOn
  exact (hc.div hd (fun z hz =>
    (add_pos_of_nonneg_of_pos z.2.property.1 (sq_pos_of_pos hz.1)).ne')).congr
    (fun z hz => integrand_apply s hz.1 z.2)

theorem integrable_integrand (s : ℝ) (n : ℕ) : IntegrableOn (integrand s) (cut n) :=
  ((continuous_integrand s).mono (cut_pos n)).integrableOn_compact isCompact_Icc

def k (s : ℝ) (n : ℕ) : C(Y,ℝ) := ∫ t in cut n, integrand s t
def g (s : ℝ) (n : ℕ) : C(Y,ℝ) := symbol s * k s n

def endpoint : Y := ⟨1,zero_le_one,le_rfl⟩

theorem k_apply (s : ℝ) (n : ℕ) (y : Y) :
    k s n y = ∫ t in cut n, integrand s t y :=
  ContinuousMap.integral_apply (integrable_integrand s n) y

theorem k_real (s : ℝ) (n : ℕ) (y : Y) :
    k s n y = ∫ t in cut n, t ^ (1-2*s) / ((y:ℝ)+t^2) := by
  rw [k_apply]
  exact setIntegral_congr_fun (cut_measurable n) fun _ ht => integrand_apply s (cut_pos n ht) y

theorem integrand_nonneg (s : ℝ) {t : ℝ} (ht : 0 < t) (y : Y) :
    0 ≤ integrand s t y := by
  rw [integrand_apply s ht y]
  have := y.property.1
  positivity

theorem k_nonneg (s : ℝ) (n : ℕ) : 0 ≤ k s n := by
  intro y
  change 0 ≤ k s n y
  rw [k_apply]
  exact integral_nonneg_of_ae ((ae_restrict_mem (cut_measurable n)).mono fun _ ht =>
    integrand_nonneg s (cut_pos n ht) y)

theorem k_mono (s : ℝ) : Monotone (k s) := by
  intro n m h y
  change k s n y ≤ k s m y
  rw [k_apply,k_apply]
  exact setIntegral_mono_set ((ContinuousMap.evalCLM ℝ y : C(Y,ℝ) →L[ℝ] ℝ).integrable_comp
    (integrable_integrand s m))
    ((ae_restrict_mem (cut_measurable m)).mono fun _ ht => integrand_nonneg s (cut_pos m ht) y)
    (cut_mono h).eventuallyLE

theorem g_apply {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) (y : Y) :
    g s n y = (y:ℝ) ^ s * k s n y := by
  rw [g,ContinuousMap.mul_apply,symbol_apply hs.1.le]

theorem g_nonneg {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) : 0 ≤ g s n := by
  intro y
  change 0 ≤ g s n y
  rw [g_apply hs]
  exact mul_nonneg (Real.rpow_nonneg y.property.1 _) (k_nonneg s n y)

theorem g_mono {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : Monotone (g s) := by
  intro n m h y
  change g s n y ≤ g s m y
  rw [g_apply hs,g_apply hs]
  exact mul_le_mul_of_nonneg_left (k_mono s h y) (Real.rpow_nonneg y.property.1 _)

theorem g_zero {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) {y : Y} (hy : (y:ℝ) = 0) :
    g s n y = 0 := by
  rw [g_apply hs,hy,Real.zero_rpow hs.1.ne',zero_mul]

theorem g_one {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) : g s n endpoint = k s n endpoint := by
  rw [g_apply hs,show (endpoint : ℝ) = 1 from rfl,Real.one_rpow,one_mul]

end Curvature.Heat.Scale
