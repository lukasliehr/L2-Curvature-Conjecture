import Curvature.Harmonic.LocalData
import Curvature.Harmonic.FirstDifference
import Curvature.Harmonic.DifferenceCutoff
import Curvature.Harmonic.DifferenceFourier.Forward

/-!
# The first difference of a localized metric component

Step 3 of Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`). The Hessian size
chosen before applying interpolation is shared by all entries. A product
term with a derivative on the cutoff is uniformly bounded in L³.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Real Topology ContDiff Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

variable {V : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {P : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} {S : Set (X 3)} {e : Fin 3} {η : Scalar} {B : ℝ → ℝ}

private theorem first_cutoff {f : Scalar} {F : Fin 3 → Scalar} {H : Fin 3 → Fin 3 → Scalar}
    (J : Jet₂ f F H) (hF : ∀ a, Regular 1 (F a)) (hη : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hB : ∀ᶠ h in 𝓝[>] (0:ℝ),
      secondSize (cutoffSecond η (delta e h 1 f) (fun a => delta e h 1 (F a))
        (fun a c => delta e h 1 (H a c))) ≤ B h) :
    Controlled volume ⊤ (fun h => 1 + √(B h)) (fun h x => η x * delta e h 1 f x) ∧
      ∀ a, Controlled volume 3 (fun h => 1 + √(B h))
        (fun h x => η x * delta e h 1 (F a) x) := by
  have hη₀ : Uniform volume ⊤ (fun _ => η) := uniform_delta_cutoff hη hk e 0
  have hη₁ (a) : Uniform volume ⊤ (fun _ => part a η) :=
    uniform_delta_cutoff (part_smooth hη a) (part_compact hk a) e 0
  have hf₂ := J.regular.uniform_two e (by decide : 1 ≤ 2)
  have hf₃ := uniform_three hf₂ (J.regular.uniform_six e le_rfl)
  have hw (h : ℝ) := ((J.delta e h 1).cutoff hη hk)
  have hu (a) : Uniform volume 2 (fun h => cutoffFirst η (delta e h 1 f)
      (fun a => delta e h 1 (F a)) a) :=
    (((hF a).uniform_two e le_rfl).mul_left hη₀).add (hf₂.mul_left (hη₁ a)) (by norm_num)
  obtain ⟨hv,hdv⟩ := first_interpolation (.of_forall hw) (hf₂.mul_left hη₀) hu hB
  refine ⟨hv,fun a => ?_⟩
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), 1 ≤ 1 + √(B h) :=
    .of_forall fun _ => le_add_of_nonneg_right (Real.sqrt_nonneg _)
  simpa only [cutoffFirst,add_sub_cancel_right] using
    (hdv a).sub ((hf₃.mul_left (hη₁ a)).mono hb) (by norm_num)

private theorem uniform_shift {p : ℝ≥0∞} {u v : Scalar} (hs : IsCompact S) (ho : S ⊆ V)
    (hu : MemLp u p volume) (he : u =ᵐ[Weighted.vol V] v) :
    Uniform (volume.restrict S) p (fun h x => v (x + h • axis e)) := by
  refine (((uniform_const hu).translate (fun h => h • axis e)).mono_measure
    Measure.restrict_le_self).congr ?_
  simpa only [delta_zero,one_smul] using eventually_delta_eq hs ho he e 0 1

private theorem restrict_product {p : ℝ≥0∞} {u v : Scalar} {b : ℝ → ℝ}
    (hs : IsCompact S) (ho : S ⊆ V) (he : u =ᵐ[Weighted.vol V] v)
    (hu : Controlled volume p b (fun h x => η x * delta e h 1 u x)) :
    Controlled (volume.restrict S) p b (fun h x => η x * delta e h 1 v x) := by
  refine (hu.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [eventually_delta_eq hs ho he e 1 0] with h hh
  simp only [zero_smul,add_zero] at hh
  filter_upwards [hh] with x hx using congrArg (η x * ·) hx

/-- All principal terms have L² norm bounded by a constant times one
plus the square root of the total Hessian size. The constant may depend
on the direction and the entry, and is uniform in the step size. -/
theorem LocalData.first_control (d : LocalData 0 V g P K) (hg : Comparable V Λ g)
    (heq : ∀ᵐ x ∂volume.restrict (V : Set (X 3)), ∀ i j,
      principal (g x)⁻¹ (K x) i j = 2 * Q (g x)⁻¹ (P x) i j)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ V)
    (e i j : Fin 3) :
    Controlled (volume.restrict (tsupport η)) 2 (fun h => 1 + √(d.total η e h))
      (fun h x => η x * (∑ a, ∑ b, (g x)⁻¹ a b * delta e h 1 (fun y => K y a b i j) x)) := by
  have hc : IsCompact (tsupport η) := hk
  have hcut (a b) := first_cutoff (B := d.total η e) (e := e) (d.jet a b)
    (d.first a b) hη hk (.of_forall fun h => d.le_total η e h a b)
  refine first_principal hg heq hc hs hη.continuous
    (.of_forall fun _ => le_add_of_nonneg_right (Real.sqrt_nonneg _)) ?_ ?_ ?_ ?_ ?_ ?_ i j
  · intro a i j
    exact uniform_const (((d.first i j a).six_le.1.restrict _).ae_eq
      (ae_restrict_of_ae_restrict_of_subset hs (d.first_eq i j a)))
  · intro a i j
    exact uniform_shift hc hs (d.first i j a).six_le.1 (d.first_eq i j a)
  · intro a b i j
    exact uniform_shift hc hs ((d.jet i j).second a b) (d.second_eq i j a b)
  · intro i j
    refine (((d.regular i j).uniform_six e (j := 1) le_rfl).mono_measure
      Measure.restrict_le_self).congr ?_
    simpa only [zero_smul,add_zero] using eventually_delta_eq hc hs (d.value_eq i j) e 1 0
  · intro i j
    exact restrict_product hc hs (d.value_eq i j) (hcut i j).1
  · intro a i j
    exact restrict_product hc hs (d.first_eq i j a) ((hcut i j).2 a)

private theorem absorb_total {n : ℕ} (d : LocalData n V g P K)
    (h : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      secondSize (d.localized η e h i j) ≤ C * (1 + √(d.total η e h))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), d.total η e h ≤ C := by
  choose C hC hc using h
  let A := ∑ i, ∑ j, C i j
  have ha : 0 ≤ A := sum_nonneg fun i _ => sum_nonneg fun j _ => hC i j
  refine ⟨2 * A + A ^ 2,by positivity,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hc i)] with t ht
  have hi : d.total η e t ≤ A * (1 + √(d.total η e t)) := by
    unfold A
    simp only [Finset.sum_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => ht i j
  have hn : 0 ≤ d.total η e t := by unfold LocalData.total secondSize; positivity
  nlinarith [sq_nonneg (A - √(d.total η e t)),Real.sq_sqrt hn]

/-- Summing over the field components before absorbing the square root
gives one eventual bound for every entry of the ordered Hessian. -/
theorem LocalData.absorb {n : ℕ} (d : LocalData n V g P K)
    (h : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      secondSize (d.localized η e t i j) ≤ C * (1 + √(d.total η e t)))
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (i j a b : Fin 3) :
    Uniform volume 2 (fun t => d.localized η e t i j a b) := by
  obtain ⟨C,hC,hb⟩ := absorb_total d h
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t ht
  refine ⟨(((d.jet i j).delta e t (n+1)).cutoff hη hk).second a b,?_⟩
  rw [mul_one]
  refine le_trans ?_ ((d.le_total η e t i j).trans ht)
  let N := fun a b => (eLpNorm (d.localized η e t i j a b) 2 volume).toReal
  exact (single_le_sum (f := N a) (fun _ _ => ENNReal.toReal_nonneg) (mem_univ b)).trans
    (single_le_sum (f := fun a => ∑ b, N a b)
      (fun _ _ => sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (mem_univ a))

end Curvature.RicciCoordinates.Difference
