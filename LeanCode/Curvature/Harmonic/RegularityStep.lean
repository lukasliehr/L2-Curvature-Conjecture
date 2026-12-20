import Curvature.Harmonic.Variable
import Curvature.Harmonic.DifferenceCutoff
import Curvature.Harmonic.DifferenceFourier
import Curvature.Harmonic.FirstControl
import Curvature.Harmonic.HigherControl

/-!
# One derivative of gain for the weak harmonic Ricci system

Steps 2–4 of `sc:harmonic:ricci-flat-smooth`. A fixed cutoff is used for
all nine equations and all three directions. The nonlinear estimate
is weaker at the first step, where all equations are absorbed together.
-/

open Filter MeasureTheory Finset Set
open scoped ENNReal Real Topology Matrix Matrix.Norms.Frobenius ContDiff
noncomputable section

namespace Curvature.RicciCoordinates.Difference.LocalData

variable {V : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {P : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} {η : Scalar} {n : ℕ} (d : LocalData n V g P K)

/-- Error terms in the Hessian where a spatial derivative hits the cutoff. -/
private def error (η : Scalar) (e : Fin 3) (i j a b : Fin 3) (h : ℝ) (x : X 3) :=
  part a η x * delta e h (n+1) (d.F i j b) x +
    (part b η x * delta e h (n+1) (d.F i j a) x +
      part a (part b η) x * delta e h (n+1) (d.u i j) x)

private theorem error_uniform (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (e i j a b : Fin 3) :
    Uniform volume 2 (d.error η e i j a b) := by
  have hc (a) := uniform_const
    ((part_smooth hη a).continuous.memLp_top_of_hasCompactSupport (part_compact hk a) volume)
  have hc' := uniform_const ((part_smooth (part_smooth hη b) a).continuous.memLp_top_of_hasCompactSupport
    (part_compact (part_compact hk b) a) volume)
  have hF (a) := (d.first i j a).uniform_two e le_rfl
  have hu := (d.regular i j).uniform_two e (Nat.le_succ (n+1))
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  exact ((hF b).mul_left (hc a)).add
    (((hF a).mul_left (hc b)).add (hu.mul_left hc') hp) hp

private theorem leading (hg : Comparable V Λ g) (heq : Equations V g P K)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ V)
    (e i j : Fin 3) :
    Controlled (volume.restrict (tsupport η)) 2 (fun h => 1 + √(d.total η e h))
      (fun h x => η x * ∑ a, ∑ b, (g x)⁻¹ a b * delta e h (n+1) (fun y => K y a b i j) x) := by
  have he := heq.mono fun _ hx => hx.2
  cases n with
  | zero => exact d.first_control hg he hη hk hs e i j
  | succ n =>
    exact (d.higher_control (Nat.succ_pos n) hg he hη hk hs e i j).mono
      (.of_forall fun _ => le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- The equation and the global representatives are compared at a
fixed step, after taking the finite intersection of the conull sets. -/
theorem controlled (hg : Comparable V Λ g) (heq : Equations V g P K)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ V)
    (e i j : Fin 3) :
    Controlled (volume.restrict (tsupport η)) 2 (fun h => 1 + √(d.total η e h))
      (fun h => contract (fun x => (g x)⁻¹) (d.localized η e h i j)) := by
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hA (a b) := uniform_const (hg.entry_top hk hs a b)
  have hE := Controlled.sum (fun a => Controlled.sum (fun b =>
    ((d.error_uniform hη hk e i j a b).mono_measure Measure.restrict_le_self).mul_left
      (r := 2) (hA a b)) hp) hp
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), 1 ≤ 1 + √(d.total η e h) :=
    .of_forall fun _ => le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ((d.leading hg heq hη hk hs e i j).add (hE.mono hb) hp).congr ?_
  have he (a b) := eventually_delta_eq hk hs (d.second_eq i j a b) e (n+1) 0
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (he a)] with h hh
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hh a)] with x hx
  simp only [zero_smul,add_zero] at hx
  simp only [contract,localized,cutoffSecond,error,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [hx a b]
  ring

theorem uniform_localized (hg : Comparable V Λ g) (heq : Equations V g P K)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ V)
    {x : X 3} (hx : x ∈ V)
    (hb : ∀ y ∈ tsupport η, ‖(g y)⁻¹ - (g x)⁻¹‖ ≤ (2 * Λ)⁻¹)
    (e i j a b : Fin 3) : Uniform volume 2 (fun h => d.localized η e h i j a b) := by
  have hp := zero_lt_one.trans_le hg.lower
  refine d.absorb ?_ hη hk i j a b
  intro i j
  obtain ⟨C,hC,h⟩ := d.controlled hg heq hη hk hs e i j
  refine ⟨6 * Λ * C,by positivity,?_⟩
  filter_upwards [h] with t ht
  have w := ((d.jet i j).delta e t (n+1)).cutoff hη hk
  have hz (a b y) (hy : y ∉ tsupport η) : d.localized η e t i j a b y = 0 :=
    cutoffSecond_zero η _ _ _ a b hy
  have he := w.near_frozen hp (inverse_lower hg hx) (isClosed_tsupport η).measurableSet hz hb ht.1
  rw [mul_assoc (6 * Λ)]
  exact he.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))

/-- Return to the fixed product ηu before passing to the Fourier limit. -/
theorem gain (hg : Comparable V Λ g) (heq : Equations V g P K)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ V)
    {x : X 3} (hx : x ∈ V)
    (hb : ∀ y ∈ tsupport η, ‖(g y)⁻¹ - (g x)⁻¹‖ ≤ (2 * Λ)⁻¹)
    (i j : Fin 3) : Regular (n+1+2) (fun y => η y * d.u i j y) := by
  have w := (d.jet i j).cutoff hη hk
  apply regular_of_delta (n+1) w.mem
  intro e
  refine ⟨_,_,.of_forall (fun t => w.delta e t (n+1)),?_⟩
  exact uniform_delta_cutoffSecond hη hk
    (fun l hl => (d.regular i j).uniform_two e (by omega))
    (fun a l hl => (d.first i j a).uniform_two e (by omega))
    (fun a b l hl => (d.second i j a b).uniform_two e (by omega))
    (d.uniform_localized hg heq hη hk hs hx hb e i j e e)

end Curvature.RicciCoordinates.Difference.LocalData
