import Curvature.Calculus.InteriorBootstrap.Tests
import Curvature.Sobolev.LocalSmoothness

/-!
# Gaining two orders from the source

For `st:fd006-1:interior-bootstrap`, prove the regularity step first
for an independent locally Sobolev source. The differentiated equation
uses the same principal matrix and one lower source order. The induction
keeps all derivatives on the original open domain.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Calculus.InteriorBootstrap
open Sobolev Mixed Weighted
open Elliptic.DifferenceQuotient (Coefficient coord coord_smoothOn applyField WeakDivergence local_hessian)


variable {Ω : Region} {m : ℕ} {u v f A b : X → ℝ} {F G : X → X}
    {q : X → Coefficient 3}

theorem gain_two (hq : ContDiffOn ℝ ∞ q Ω) (hp : ∀ x ∈ Ω, (q x).PosDef)
    (hu : LocalSobolev Ω 1 u) (hf : LocalL2 Ω f)
    (h : Tested Ω (flux Ω q u) f) : LocalSobolev Ω 2 u := by
  have ha := (weak_iff (fun i => (local_flux hq hu i).localL2)).mpr h
  obtain ⟨H,hH⟩ := local_hessian hq hp hu.localL2 hu.weak_gradient
    hu.gradient_local hf ha
  have hh : LocalL2 Ω H := hH.1
  exact local_of_hessian hu.localL2 hu.gradient_local hh hu.weak_gradient
    ((Elliptic.weak_hessian_eq hu.weak_gradient hu.gradient_local.locallyIntegrable
      hh.locallyIntegrable).mp hH.2)

theorem gain (hq : ContDiffOn ℝ ∞ q Ω) (hp : ∀ x ∈ Ω, (q x).PosDef)
    (hu : LocalSobolev Ω (m+1) u) (hf : LocalSobolev Ω m f)
    (h : Tested Ω (flux Ω q u) f) : LocalSobolev Ω (m+2) u := by
  induction m generalizing u f with
  | zero => exact gain_two hq hp hu hf.localL2 h
  | succ m ih =>
    have hu₂ := hu.of_le (by omega : 2 ≤ m+1+1)
    apply promote (hu.of_le (by omega : 1 ≤ m+1+1))
    intro k
    have hc := local_flux (coord_smoothOn hq k) hu
    have h₁ := h.diff (hf.of_le (by omega)) k
      (G := fun x => flux Ω q (part Ω k u) x + flux Ω (coord k q) u x)
      (fun i => derivative_flux hq hu₂ i k)
    have h₂ := h₁.subtract (F := flux Ω q (part Ω k u)) (G := flux Ω (coord k q) u)
      (fun i => (local_flux hq (hu₂.first_derivative k) i).localL2)
      (fun i => (hc i).of_le (by omega)) (hf.first_derivative k).localL2
    exact ih (hu.first_derivative k) (local_sub (hf.first_derivative k) (local_div hc)) h₂

theorem all_orders (hq : ContDiffOn ℝ ∞ q Ω) (hp : ∀ x ∈ Ω, (q x).PosDef)
    (hA : ContDiffOn ℝ ∞ A Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hu : LocalSobolev Ω 1 u)
    (h : WeakDivergence Ω (flux Ω q u) (fun x => A x * u x + b x)) :
    ∀ m : ℕ, LocalSobolev Ω (m+1) u := by
  have hh := (weak_iff (fun i => (local_flux hq hu i).localL2)).mp h
  intro m
  induction m with
  | zero => exact hu
  | succ m ih =>
    have hb' : LocalSobolev Ω m b :=
      classical_localSobolev (hb.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
    exact gain hq hp ih (local_add ((ih.of_le (Nat.le_succ m)).mul_smooth hA) hb') hh

theorem representative (hq : ContDiffOn ℝ ∞ q Ω) (hp : ∀ x ∈ Ω, (q x).PosDef)
    (hA : ContDiffOn ℝ ∞ A Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hu : LocalSobolev Ω 1 u)
    (h : WeakDivergence Ω (flux Ω q u) (fun x => A x * u x + b x)) :
    ∃ v, ContDiffOn ℝ ∞ v Ω ∧ v =ᵐ[vol Ω] u ∧
      ∀ w, ContDiffOn ℝ ∞ w Ω → w =ᵐ[vol Ω] u → EqOn w v Ω := by
  have hh := all_orders hq hp hA hb hu h
  have ha : AllLocalPartials Ω u :=
    fun α => (hh (degree α)).exists_deriv ⟨α,Weighted.mem_indices.mpr (Nat.le_succ _)⟩
  exact local_smoothness_total hu.localL2 ha

end Curvature.Calculus.InteriorBootstrap
