import Curvature.Initial.Cap.Outer.Frame
import Curvature.Initial.Cap.Outer.Identification
import Curvature.Initial.Cap.Outer.Integer

/-!
# Exterior derivatives in both cap metrics

Lemma 72.27, `st:fd096-3:outer-integrals`. The joint estimate
chooses one constant for both metrics, every phase, every direction,
every orthonormal angular frame and every smooth entire graph with
the specified slope bound. The graph estimate works in any rotated
coordinates, including both orientations.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real ENNReal
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Parabolic.Graph (Field Plane)
open Angular (Sphere)
open RicciCoordinates (Mat)
open CapArea (Frame)
open Inversion (Seed)
open EntireGraph (area)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)

def L2 (μ : Measure X) (f : X → Array) :=
  eLpNorm (α := NullMeasurableSpace X (μ.restrict region))
    f 2 (μ.restrict region).completion

theorem L2_eq (μ : Measure X) {f : X → Array} (hf : Continuous f) :
    L2 μ f = eLpNorm f 2 (μ.restrict region) :=
  eLpNorm_completion_eq hf.aestronglyMeasurable _

def bulk {w : Sphere} (b : Frame w) (f : Pair → Output) :=
  (⨆ x ∈ region, ‖V b f x‖ₑ) + (⨆ x ∈ region, ‖F b f x‖ₑ) + L2 volume (F b f)

structure Result (G k : Field) (u : Seed) (C η : ℝ) : Prop where
  exterior : ∀ {w : Sphere} (b : Frame w), bulk b (actual G k u) ≤ ENNReal.ofReal (C * η)
  graph : ∀ {w : Sphere} (b : Frame w), ∀ Q : Mat 3, Qᵀ * Q = 1 →
    ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → (∀ y, ‖fderiv ℝ f y‖ ≤ 1/2) →
      L2 (area Q G f) (F b (actual G k u)) ≤ ENNReal.ofReal (C * η)
  integer_bound : ∀ w : Sphere, integer volume 1 (cut (actual G k u) w) ≤ ENNReal.ofReal (C * η)

def total (C B : ℝ) :=
  max 1 (max (arrayCost C + arrayCost C + arrayCost C * mass 3)
    (max (arrayCost C * (4 * mass 2)) (4 * (6 + 6*B) * (arrayCost C * mass 3))))

variable {G k : Field} {u : Seed} {C η B : ℝ} {w : Sphere}
    (h : Compare G k u C η) (hG : ∀ x, G x ∈ admissible) (hc : 0 ≤ C) (hη : 0 ≤ η)

include h hG hc hη

theorem Compare.bulk_bound (b : Frame w) :
    bulk b (actual G k u) ≤ ENNReal.ofReal
      ((arrayCost C + arrayCost C + arrayCost C * mass 3) * η) := by
  have ha := arrayCost_nonneg hc
  have hm := mass_nonneg 3
  have h₁ : (⨆ x ∈ region, ‖V b (actual G k u) x‖ₑ) ≤ ENNReal.ofReal (arrayCost C * η) := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.V_bound hc hη b hx)
  have h₂ : (⨆ x ∈ region, ‖F b (actual G k u) x‖ₑ) ≤ ENNReal.ofReal (arrayCost C * η) := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h.F_bound hG hc hη b hx).trans
      (mul_le_of_le_one_right (mul_nonneg ha hη) (weight_le x)))
  rw [bulk,L2_eq volume (smooth_F h.smooth b).continuous,add_mul,add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (add_le_add h₁ h₂) (h.volume_bound hG hc hη b)

theorem Compare.result (hb : 1 ≤ B) (hB : ∀ x : X, ‖fderiv ℝ ρ x‖ ≤ B) :
    Result G k u (total C B) η := by
  refine ⟨?_,?_,?_⟩
  · intro w b
    exact (h.bulk_bound hG hc hη b).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hη))
  · intro w b Q hQ f hf hs
    rw [L2_eq _ (smooth_F h.smooth b).continuous]
    exact (h.graph_bound hG hc hη b hQ hf hs).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))) hη))
  · intro w
    have hh := (cut_bound h.smooth hb hB (CapArea.frame w)).trans
      (mul_le_mul_right (h.volume_bound hG hc hη (CapArea.frame w)) _)
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 4 * (6+6*B)),← mul_assoc] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hη))

omit h hG hc hη in
theorem outer_integrals {c : Choices} {S : Setup c} (p : Parameters S)
    {D : ℝ} (hd : 1 ≤ D) :
    (ContDiff ℝ ∞ ρ ∧ ∀ x : X, ρ x ∈ Icc (0:ℝ) 1 ∧
        (‖x‖ ≤ r₀ → ρ x = 1) ∧ (r₁ ≤ ‖x‖ → ρ x = 0)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : CutoffInput p, d.d.η.toReal ∈ Ioc (0:ℝ) 1 →
      ∀ u : Seed, Phase D d.d.η.toReal u →
      ∀ G k : Field, Chosen d G k → Result G k u C d.d.η.toReal := by
  obtain ⟨B,hb,hB⟩ := cutoff_derivative
  obtain ⟨C,hC,h⟩ := compare hd (geometricCost_pos p).le
  refine ⟨⟨cutoff.1,cutoff.2.2⟩,total C B,le_max_left _ _,?_⟩
  intro d hs u hu G k hg
  exact (h ⟨hs.1.le,hs.2⟩ hu hg.geometry).result hg.geometry.admissible
    (zero_le_one.trans hC) hs.1.le hb hB

end Curvature.Initial.Cap.Outer
