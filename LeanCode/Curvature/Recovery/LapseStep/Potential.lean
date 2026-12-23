import Curvature.Coulomb.Window.PathProducts
import Curvature.Recovery.LapseStep.Metric

/-!
# The potential of the lapse equation

Step 1 of Lemma `st:classical-lapse:recovery-step`. The potential `V = √(det g) |k|²_g` is the
Frobenius product of `k` with the tensor whose two indices are raised. One factor `k` is a path in
`H^m` and all others are paths in `C_b^m`, so `V` is a path in every `H^m`. The factors in `L³` and
in `L²` give the paths in `L^{3/2}` and in `L^{6/5}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Coulomb Curvature.Coulomb.Window Curvature.Elliptic.WindowEnergy
noncomputable section

namespace Curvature.Recovery.LapseStep

open Coulomb (Mat₃ fluxMap frobenius_inner)
open Coulomb.Window (BoundedPath LebesguePath SobolevPath densityMap)
open Weighted (X)

scoped instance one_le_three_halves : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) :=
  ⟨(ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inr (by simp))).mpr (by norm_num)⟩

/-- The weighted square length `√(det G) |K|²_G`, with all indices summed. -/
def potential (G K : Mat₃) : ℝ :=
  densityMap G * ∑ i, ∑ j, ∑ a, ∑ c, G⁻¹ i a * G⁻¹ j c * K i j * K a c

/-- The density times the tensor with both indices raised. -/
def raised (G K : Mat₃) : Mat₃ := fluxMap G * K * (G⁻¹)ᵀ

theorem potential_inner (G K : Mat₃) : potential G K = ⟪raised G K, K⟫ := by
  rw [frobenius_inner, potential, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [raised, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  change _ = densityMap G * G⁻¹ i a * K a c * G⁻¹ j c * K i j
  ring

/-- Transposition of matrices as a bounded map. -/
def transposeL : Mat₃ →L[ℝ] Mat₃ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap

theorem transposeL_apply (A : Mat₃) : transposeL A = Aᵀ := rfl

/-- A smooth nonnegative potential with the norm paths used in the energy equation. -/
structure PotentialPath (s₀ s₁ : ℝ) (l : ℕ∞) (V : ℝ → X → ℝ) : Prop where
  smooth : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (V t)
  nonneg : ∀ t ∈ Icc s₀ s₁, ∀ x, 0 ≤ V t x
  sobolev : ∀ m, SobolevPath s₀ s₁ l m V
  three_halves : LebesguePath (3 / 2) s₀ s₁ l V
  six_fifths : LebesguePath (6 / 5) s₀ s₁ l V

variable {s₀ s₁ Λ t : ℝ} {l : ℕ∞} {G K : ℝ → X → Mat₃}

theorem raised_sobolev (h : MetricArray s₀ s₁ Λ l G) (hs : s₀ ≤ s₁) {m : ℕ}
    (hK : SobolevPath s₀ s₁ l m K) :
    SobolevPath s₀ s₁ l m fun t x => raised (G t x) (K t x) := by
  have h₁ : SobolevPath s₀ s₁ l m fun t x => fluxMap (G t x) * K t x :=
    SobolevPath.apply₂ (ContinuousLinearMap.mul ℝ Mat₃) (h.flux_path hs m) hK
  exact SobolevPath.apply₂ (ContinuousLinearMap.mul ℝ Mat₃).flip
    ((h.inverse_path hs m).linear transposeL) h₁

theorem raised_smooth (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁)
    (hK : ContDiff ℝ ∞ (K t)) : ContDiff ℝ ∞ fun x => raised (G t x) (K t x) :=
  ((ContinuousLinearMap.mul ℝ Mat₃).contDiff.comp
    (((ContinuousLinearMap.mul ℝ Mat₃).contDiff.comp (h.flux_field ht)).clm_apply hK)).clm_apply
      (transposeL.contDiff.comp (h.inverse_field ht))

theorem potential_smooth (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁)
    (hK : ContDiff ℝ ∞ (K t)) : ContDiff ℝ ∞ fun x => potential (G t x) (K t x) := by
  simp only [potential_inner]
  exact (raised_smooth h ht hK).inner ℝ hK

/-- The potential of the lapse equation has all the norm paths. -/
theorem potential_path (h : MetricArray s₀ s₁ Λ l G) (hs : s₀ ≤ s₁)
    (hK : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (K t)) (hP : ∀ m, SobolevPath s₀ s₁ l m K)
    (hn : ∀ t ∈ Icc s₀ s₁, ∀ x, 0 ≤ potential (G t x) (K t x)) :
    PotentialPath s₀ s₁ l fun t x => potential (G t x) (K t x) := by
  let T : Mat₃ →L[ℝ] Mat₃ →L[ℝ] ℝ := innerSL ℝ
  have he (t : ℝ) (x : X) : T (raised (G t x) (K t x)) (K t x) = potential (G t x) (K t x) :=
    (potential_inner _ _).symm
  have hr (m : ℕ) := raised_sobolev h hs (hP m)
  refine ⟨fun t ht => potential_smooth h ht (hK t ht), hn, fun m => ?_, ?_, ?_⟩
  · have hb : BoundedPath s₀ s₁ l m fun t x => raised (G t x) (K t x) :=
      (hr (m + 2)).bounded fun t ht => (raised_smooth h ht (hK t ht)).continuous
    exact (SobolevPath.apply₂ T hb (hP m)).congr fun t _ => funext fun x => (he t x).symm
  · haveI : ENNReal.HolderTriple 3 3 (3 / 2) :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
    exact (LebesguePath.apply₂ (p := 3) (q := 3) (s := 3 / 2) T
      ((hr 2).power 3 (by norm_num)) ((hP 2).power 3 (by norm_num))).congr
        fun t _ => .of_forall (he t)
  · haveI : ENNReal.HolderTriple 2 3 (6 / 5) :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
    exact (LebesguePath.apply₂ (p := 2) (q := 3) (s := 6 / 5) T (hr 0).lebesgue
      ((hP 2).power 3 (by norm_num))).congr fun t _ => .of_forall (he t)

end Curvature.Recovery.LapseStep
