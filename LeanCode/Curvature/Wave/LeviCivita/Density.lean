import Curvature.Wave.LeviCivita.Parallel
import Curvature.Geometry.Temporal.Density
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Contracting the Christoffel symbols

For `st:wave:levi-civita` (3). Apply Jacobi's identity at the parameter of
one coordinate line. The extension used for its one-sided derivative
does not impose a field equation, signature or symmetry off the slab.
-/

open Matrix
open scoped Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ}

open scoped Matrix.Norms.Elementwise in
private theorem log_density_line {A : ℝ → Mat (d+1)} {D : Mat (d+1)}
    {t : ℝ} {S : Set ℝ} (ht : t ∈ S) (hu : (A t).det ≠ 0)
    (h : ∀ i j, HasDerivWithinAt (fun r => A r i j) (D i j) S t) :
    HasDerivWithinAt (fun r => Real.log (ρ (A r))) (((A t)⁻¹ * D).trace / 2) S t := by
  obtain ⟨B,hB,hd⟩ := Temporal.extend_matrix (A := A) (C := fun i j => D i j) ht h
  let L : (Fin (d+1) → Fin (d+1) → ℝ) →L[ℝ] Mat (d+1) :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : HasDerivAt B D t := by
    have hc : HasDerivAt (fun r i j => B r i j) (fun i j => D i j) t :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hd i)
    exact L.hasFDerivAt.comp_hasDerivAt t hc
  have hh := (hasDerivAt_log_abs_det hf (by rwa [hB t ht])).2.div_const 2
  rw [hB t ht] at hh
  simp only [ρ,Real.log_sqrt (abs_nonneg _)]
  exact hh.hasDerivWithinAt.congr (fun r hr => by rw [hB r hr]) (by rw [hB t ht])

open scoped Matrix.Norms.L2Operator

variable (M : CoordinateMetric d) {p : Point d}

theorem log_density_has (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.domain.HasPartial i (fun q => Real.log (ρ (M.g q))) (M.Γ p i).trace p := by
  have hh := log_density_line (A := fun t => M.g (CoordinateDomain.curve i p t))
    (D := M.domain.derivative i M.g p) (M.domain.origin_mem hp i)
    (by rw [CoordinateDomain.curve_self]; exact (M.lorentz p hp).det_neg.ne)
    ((M.smooth 1).has hp i).coeff
  simp only [CoordinateDomain.curve_self,M.trace_compatibility hp,mul_div_cancel_left₀ _
    (two_ne_zero : (2:ℝ) ≠ 0)] at hh
  exact hh

theorem christoffel_trace (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    (∑ j, M.Γ p j j i) = M.domain.derivative i (fun q => Real.log (ρ (M.g q))) p := by
  rw [(M.log_density_has hp i).eq hp,trace]
  exact Finset.sum_congr rfl fun j _ => M.torsion_free hp j i j

theorem density_has (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.domain.HasPartial i (fun q => ρ (M.g q)) (ρ (M.g p) * (M.Γ p i).trace) p := by
  have hd : M.domain.HasPartial i (fun q => Real.exp (Real.log (ρ (M.g q))))
      (ρ (M.g p) * (M.Γ p i).trace) p := by
    have hh := HasDerivWithinAt.exp (M.log_density_has hp i)
    rw [CoordinateDomain.curve_self,Real.exp_log (density_pos (M.lorentz p hp))] at hh
    exact hh
  exact hd.congr hp fun q hq => (Real.exp_log (density_pos (M.lorentz q hq))).symm

end Curvature.Wave.CoordinateMetric
