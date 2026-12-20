import Curvature.Harmonic.LocalData
import Curvature.Harmonic.DifferenceFourier.Forward
import Curvature.Harmonic.DifferenceProducts
import Curvature.Harmonic.FirstDifference.Interpolation

/-!
# Local control of the differentiated principal part

Steps 1–3 of `sc:harmonic:ricci-flat-smooth` for orders at least two.
The Sobolev hypotheses are on global representatives. Their local a.e.
agreement with the metric and its jets suffices on the cutoff support.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

/-- Interpolate L² and L⁶ using L³ and apply Hölder to the square. -/
theorem uniform_four {μ : Measure (X 3)} {u : ℝ → Scalar}
    (h₂ : Uniform μ 2 u) (h₆ : Uniform μ 6 u) : Uniform μ 4 u := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨C,_,hc⟩ := (uniform_three h₂ h₆).mul (r := 2) h₆
  obtain ⟨_,_,h₂⟩ := h₂
  refine ⟨√C, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hc,h₂] with t ht ht₂
  have he : eLpNorm (fun x => u t x * u t x) 2 μ = eLpNorm (u t) 4 μ ^ 2 := by
    have hr := eLpNorm_norm_rpow (μ := μ) (p := 2) (u t) (by norm_num : (0:ℝ) < 2)
    rw [ENNReal.ofReal_ofNat, show (2:ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.rpow_two] at hr
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← sq] using hr
  refine ⟨⟨ht₂.1.1, ?_⟩, ?_⟩
  · have hf := ht.1.2
    rw [he] at hf
    by_contra! htop
    simp [top_unique htop] at hf
  · rw [mul_one]
    apply Real.le_sqrt_of_sq_le
    simpa only [he, ENNReal.toReal_pow, mul_one] using ht.2

variable {V : Region₃} {S : Set (X 3)} {Λ : ℝ} {m n a r : ℕ}

/-- An order-r representative of an order-a jet entry supplies the
translated estimates when the available total order is at least m+1. -/
theorem Regular.translated_of_ae {f w : Scalar} (hf : Regular r f)
    (he : f =ᵐ[volume.restrict V] w) (hc : IsCompact S) (hs : S ⊆ V) (e : Fin 3)
    (hm : 1 ≤ m) (hr : m+1 ≤ r+a) : Translated S e m a w := by
  intro j k _
  have ht {p : ℝ≥0∞} (hp : Uniform volume p (fun h => delta e h j f)) :
      Uniform (volume.restrict S) p (fun h x => delta e h j w (x + k • (h • axis e))) :=
    ((hp.translate (fun h => k • (h • axis e))).mono_measure Measure.restrict_le_self).congr
      (eventually_delta_eq hc hs he e j k)
  exact ⟨fun _ => ht (hf.uniform_two e (by omega)),
    fun _ => ht (uniform_four (hf.uniform_two e (by omega)) (hf.uniform_six e (by omega))),
    fun _ => ht (hf.uniform_top e (by omega))⟩

/-- Uniform in the positive step size, for each scalar component and
each coordinate direction. The cutoff is fixed before the step tends to zero. -/
theorem LocalData.higher_control {g : X 3 → Mat 3} {P : X 3 → Jet 3} {K : X 3 → Fin 3 → Jet 3}
    (d : LocalData n V g P K) (hn : 1 ≤ n) (hg : Comparable V Λ g)
    (heq : ∀ᵐ x ∂volume.restrict V, ∀ i j,
      principal (g x)⁻¹ (K x) i j = 2 * Q (g x)⁻¹ (P x) i j)
    {η : Scalar} (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ V)
    (e i j : Fin 3) :
    Uniform (volume.restrict (tsupport η)) 2 (fun h x => η x *
      (∑ a, ∑ b, (g x)⁻¹ a b * delta e h (n+1) (fun y => K y a b i j) x)) := by
  have hm : 1 ≤ n+1 := by omega
  have hu (i j) : Translated (tsupport η) e (n+1) 0 (fun x => g x i j) :=
    (d.regular i j).translated_of_ae (d.value_eq i j) hk hs e hm le_rfl
  have hF (a i j) : Translated (tsupport η) e (n+1) 1 (fun x => P x a i j) :=
    (d.first i j a).translated_of_ae (d.first_eq i j a) hk hs e hm le_rfl
  have hH (a b i j) : Translated (tsupport η) e (n+1) 2 (fun x => K x a b i j) :=
    (d.second i j a b).translated_of_ae (d.second_eq i j a b) hk hs e hm le_rfl
  have hp := uniform_principal hg hk hs heq (by omega : 2 ≤ n+1) hu hF hH i j
  exact hp.mul_left (uniform_const (hη.continuous.memLp_top_of_hasCompactSupport hk _))

end Curvature.RicciCoordinates.Difference
