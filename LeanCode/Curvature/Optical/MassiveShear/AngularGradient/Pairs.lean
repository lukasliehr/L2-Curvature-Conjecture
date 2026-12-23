import Curvature.Optical.MassiveShear.AngularGradient.Image

/-!
# The entries of the residual source and of its angular derivative

For `st:fd116-2:angular-gradient`. The sources `g⁰ = (iχ̂,√2(-β+𝒬))` and `g` of the residual block
and of its angular derivative have components with common bounds. Here `|𝒬| ≤ 2q²` with the
sectional size `q` of the optical coefficients.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open AngularGradient (Entry)
open Angular (Sphere Space planeAt)
open Heat.Parameter (Time)
open PhaseSlab (chiHat tau)
open Sharp (X)
open Sharp.Frame (Word)
open Transverse (Sized)

/-- The entries on a cut of a pair of covariant tensors of order two and one. -/
def Sheet.entries {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)
    (U : X → (ℝ × Space) [×2]→L[ℝ] ℝ) (V : X → (ℝ × Space) [×1]→L[ℝ] ℝ)
    (k : Word 2 ⊕ Fin 2) (y : X) : ℝ :=
  Sum.elim (fun w : Word 2 => U y fun i => C.E y (w i)) (fun i => V y ![C.E y i]) k

/-- Common bounds for the entries of a pair whose one-form has a factor. -/
theorem Sheet.entries_bound {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)
    {U : X → (ℝ × Space) [×2]→L[ℝ] ℝ} {α : X → (ℝ × Space) →L[ℝ] ℝ} {c a b : ℝ} {F : X → ℝ}
    (hU : ∀ w : Word 2, Entry F (fun y => U y fun i => C.E y (w i)) a b)
    (hα : ∀ i, Entry F (fun y => c * α y (C.E y i)) a b) (k : Word 2 ⊕ Fin 2) :
    Entry F (C.entries U (fun y => c • AngularGeometry.one (α y)) k) a b := by
  rcases k with w | i
  · exact hU w
  · exact hα i

private theorem quadratic_algebra {τ c k m q : ℝ} (hτ : |τ| ≤ 3/2*c) (hc : c ≤ q) (h₀ : 0 ≤ c)
    (hk : k ≤ q) (h₁ : 0 ≤ k) (hm : m ≤ c*k) : |τ/2| * k + m ≤ 2*(q*q) := by
  have hq := h₀.trans hc
  have e₁ : |τ/2| ≤ 3/4*q := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have e₂ : |τ/2| * k ≤ 3/4*q*q := mul_le_mul e₁ hk h₁ (by positivity)
  have e₃ : c*k ≤ q*q := mul_le_mul hc hk h₁ hq
  nlinarith [mul_nonneg hq hq]

/-- `|𝒬| ≤ 2q²`. -/
theorem Geometry.quadratic_size {S : ℝ} (G : Geometry S) (θ : Sphere) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) : G.phase.size p θ (AngularGeometry.one (G.quadratic p θ)) ≤
      2 * (G.opticalSize θ p * G.opticalSize θ p) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨⟨-,h₁,-⟩,h₂,-⟩ := G.optical_sizes θ p
  obtain ⟨e,h,-,-⟩ := exists_pair (P := G.phase) hp hθ
  have h₃ := h.mulV_le hp hθ (form_proj (P := G.phase) hp hθ
    ((chiHat_screen G.phase).screen p hp θ hθ)).2 (G.phase.jet p θ).kappa
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (G.chiHat_size θ hp)
    (G.phase.size_nonneg (AngularGeometry.one (G.phase.jet p θ).kappa)))
  have h₅ := trace_le hp hθ (P := G.phase) (G.phase.laws hp hθ).chi_proj_left
  rw [Geometry.quadratic,map_sub,map_smul]
  refine (G.phase.size_sub _ _).trans ?_
  rw [G.phase.size_smul]
  exact quadratic_algebra h₅ h₁ (G.phase.size_nonneg _) h₂ (G.phase.size_nonneg _) h₄

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The shear is small in `L²` on every cut. -/
theorem chiHat_entry (w : Word 2) : Sized 2 (fun y => two (chiHat D.phase ((D.sheet v θ t).Φ y) θ)
    fun i => (D.sheet v θ t).E y (w i)) (2*(K*η)) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨⟨h₁,-⟩,-⟩ := sum_terms (D.bounds v θ).ordinary
  have h := (D.face v θ).tensor_square (D.bounds v θ) t.property
    (screen_tensor (chi_screen D.phase) hθ) h₁
  refine (h.of_le zero_le_one ((D.sheet v θ t).entry_smooth
    (screen_tensor (chiHat_screen D.phase) hθ) w).continuous fun y => ?_).mono (one_mul _).le
  rw [one_mul]
  exact ((D.sheet v θ t).component_le y _ w).trans
    ((D.chiHat_size θ (D.sheet v θ t).time).trans (le_abs_self _))

/-- The one-form `𝒬` is small in `L²` on every cut. -/
theorem quadratic_entry (i : Fin 2) : Sized 2 (fun y => D.quadratic ((D.sheet v θ t).Φ y) θ
    ((D.sheet v θ t).E y i)) (200*K^2*η) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h := ((D.optical_four v θ t).mul (D.optical_four v θ t)).smul (c := 2) zero_le_two
  refine (h.of_le zero_le_one ((D.sheet v θ t).entry_smooth
    (screen_tensor (quad_screen D.phase) hθ) ![i]).continuous fun y => ?_).mono ?_
  · rw [one_mul]
    exact ((D.sheet v θ t).component_one y _ i).trans
      ((D.quadratic_size θ (D.sheet v θ t).time).trans (le_abs_self _))
  · have hη := D.size
    have h₁ : η*η ≤ η := mul_le_of_le_one_left hη.1 hη.2
    have h₂ : 200*K^2*(η*η) ≤ 200*K^2*η := mul_le_mul_of_nonneg_left h₁ (by positivity)
    linarith

/-- The entries of the source of the residual. -/
theorem source_entries (ϑ : planeAt θ) (k : Word 2 ⊕ Fin 2) :
    Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y)) ((D.sheet v θ t).entries
      (fun y => two (chiHat D.phase ((D.sheet v θ t).Φ y) θ))
      (fun y => √2 • AngularGeometry.one (-D.phase.beta ((D.sheet v θ t).Φ y) θ +
        D.quadratic ((D.sheet v θ t).Φ y) θ)) k) |√2| (sourceCost K * η) := by
  have hK := D.K_pos.le
  have hη := D.size.1
  refine (D.sheet v θ t).entries_bound (fun w => ?_) (fun i => ?_) k
  · refine (Entry.of_sized (D.chiHat_entry v θ t w)).mono (abs_nonneg _) ?_
    have h : 0 ≤ |√2| * (K + 200*K^2) * η := by positivity
    rw [sourceCost]
    linarith
  · refine (((D.beta_entry v θ t ϑ i).neg.add
      (.of_sized (D.quadratic_entry v θ t i))).scale √2).mono (by rw [add_zero,mul_one]) ?_
    have h : 0 ≤ K * η := by positivity
    rw [sourceCost]
    linarith

variable {D} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) {ϑ : planeAt θ}
    (hϑ : ‖ϑ‖ = 1)
include H hϑ

/-- The entries of the source of the angular derivative. -/
theorem Split.image_entries (k : Word 2 ⊕ Fin 2) :
    Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y)) ((D.sheet v θ t).entries
      (fun y => D.residualFirst Z t ((D.sheet v θ t).Φ y) θ (direction θ ϑ))
      (fun y => √2 • AngularGeometry.one
        (D.residualSecond U t ((D.sheet v θ t).Φ y) θ (direction θ ϑ))) k)
          (|√2| * secondWeight K) (imageCost T prof * η) := by
  have h₂ := (H.second_entry v θ t hϑ 0)
  have e : imageCost T prof * η = firstCost T prof * η + |√2| * (secondCost T prof * η) := by
    rw [imageCost]
    ring
  rw [e]
  exact (D.sheet v θ t).entries_bound (fun w => (Entry.of_sized (H.first_entry v θ t hϑ w)).mono
    (mul_nonneg (abs_nonneg _) h₂.weight) (le_add_of_nonneg_right
      (mul_nonneg (abs_nonneg _) h₂.weak.nonneg)))
    (fun i => ((H.second_entry v θ t hϑ i).scale √2).mono le_rfl
      (le_add_of_nonneg_left (H.first_entry v θ t hϑ ![0,0]).nonneg)) k

end Prepared

end Curvature.Optical.MassiveShear
