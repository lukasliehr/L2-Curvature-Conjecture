import Curvature.Registration.Prefix.JetEnergy.Diagonal
import Curvature.Registration.Prefix.JetEnergy.Quadratic
import Curvature.Registration.Prefix.JetEnergy.Spatial
import Curvature.Registration.Prefix.JetEnergy.Temporal
import Curvature.ScalarRegion.ConnectionProducts.Wave

/-!
# Comparing the scalar and covariant sources

Lemma `jet:energy`, Steps 2 and 3. Apply the tensor wave identity
with its signed temporal terms before estimating the norm. Keep the
spatial contraction as a single quantity throughout.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration.UnitSlab

open Tensor (Entries curvatureAction)
open ScalarRegion.ConnectionProducts
open ScalarRegion (partialLength arrayLength)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)

private theorem difference {V : Type*} [NormedAddCommGroup V] {u v a b c d e f : V}
    (h : u - v = 2 • a - 2 • b - c + d + e - f) :
    ‖v‖ ≤ ‖u‖ + 2 * ‖a‖ + 2 * ‖b‖ + ‖c‖ + (‖d‖ + ‖e‖ + ‖f‖) := by
  have hh (x : V) : ‖2 • x‖ ≤ 2 * ‖x‖ := by rw [two_smul,two_mul]; exact norm_add_le _ _
  have hab := (norm_sub_le _ _).trans (add_le_add (hh a) (hh b))
  have hc := (norm_sub_le _ c).trans (add_le_add hab le_rfl)
  have hd := (norm_add_le _ d).trans (add_le_add hc le_rfl)
  have he := (norm_add_le _ e).trans (add_le_add hd le_rfl)
  have hf := (norm_sub_le _ f).trans (add_le_add he le_rfl)
  have hs : ‖v‖ ≤ ‖u‖ + ‖u-v‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le u (u-v)
  rw [h] at hs
  exact hs.trans ((add_le_add le_rfl hf).trans_eq (by ring))

variable (R : UnitSlab true) (q : ℕ) (p : R.M) {j : ℕ}

theorem scalar_source_norm :
    ScalarRegion.arrayLength (fun J => R.C.box (R.w q J) p) =
      ‖scalarBox R.C (R.W q) p‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),norm_sq,Fintype.sum_subsingleton _ Fin.elim0]
  simp only [W,scalarBox,Matrix.of_apply,jet_component]
  rfl

theorem scalar_source_le (hq : q+1 ≤ j) :
    let d := ((4+j : ℕ) : ℝ)
    let L := Regional.length R (R.W q) p
    let a := R.arrayLength R.C.A p
    ScalarRegion.arrayLength (fun J => R.C.box (R.w q J) p) ≤
      ‖R.jetBox q p‖ + 2 * ‖spatialProduct R.C (R.W q) p‖ +
      (2*d) * (R.arrayLength R.A₀ p * partialLength R.C (R.w q) p) +
      d * (R.arrayLength (R.dt R.A₀) p * L) +
      (4*d + 4*d^2) * ((a*a) * L) := by
  intro d L a
  have hn : 4+q ≤ 4+j := by omega
  have hd : 0 ≤ d := by unfold d; positivity
  have h₀ : ‖R.C.A 0 p‖ = R.arrayLength R.A₀ p := (R.single_length R.A₀ p).symm
  have h₁ : ‖Connection.matrix R.C.T (R.C.A 0) p‖ =
      R.arrayLength (R.dt R.A₀) p := (R.single_length (R.dt R.A₀) p).symm
  have hs := Cartan.curvature_smooth R.C.atlas R.C.metric.toSmoothMetric (b₄).toBasis univ q
  have he := traced_hessian R.C (b₄).toBasis isOpen_univ hs (mem_univ p)
  rw [R.scalar_source_norm]
  refine (difference he).trans (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_)
  · refine (mul_le_mul_of_nonneg_left (slot_le hn (R.C.A 0 p) (dz R.C 0 (R.W q) p))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (R.time_norm q p)
      (mul_nonneg hd (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [h₀]; ring
  · exact (slot_le hn (Connection.matrix R.C.T (R.C.A 0) p) (array R.C (R.W q) p)).trans_eq
      (by rw [h₁,R.jet_norm,mul_assoc])
  · exact (R.quadratic_le p hn (array R.C (R.W q) p)).trans_eq (by rw [R.jet_norm])

end Curvature.Registration.UnitSlab
