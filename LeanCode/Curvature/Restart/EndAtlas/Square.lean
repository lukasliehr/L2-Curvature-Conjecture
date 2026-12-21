import Curvature.Introduction.Development.Atlas
import Curvature.Restart.WeightedData.Continuity.Strong
import Curvature.Hilbert.NFAtlas.Partial

/-!
# Comparing Cartesian end integrals on the shell and tail

The squared norm of a matrix field in Frobenius norm is precisely
the sum of the squares over its nine entries. Spatial derivatives
on either open subset use only the germ of the field there.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.EndAtlas
open Harmonic (X metricMatrix)
open Weighted (exterior vol)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)

namespace Shell

open Weighted (MemWeighted Hs normSq weightedNorm weight exponent Index JetIndex)
open Sobolev (axis)
open Extension.Classical (classicalPartial)
open Exterior.Continuity (outer shell shell_compact)
open ClassicalLapse.NFAtlas (partial_congr partial_post)
open Initial (endSquare)

abbrev Mat := RicciCoordinates.Mat 3

variable {m : ℕ} {δ r : ℝ} {a : X → EndChart.Array} {f g : X → Mat}

def kernel (δ : ℝ) (α : Index) (f : X → Mat) (x : X) :=
  weight x ^ (2 * exponent δ α) *
    ∑ i : Fin 3, ∑ j : Fin 3, |classicalPartial α (fun y => f y i j) x| ^ 2

def localSq (r : ℝ) (m : ℕ) (δ : ℝ) (f : X → Mat) :=
  ∑ α : JetIndex m, ∫⁻ x in shell 1 (r+1+1), ENNReal.ofReal (kernel δ α.val f x)

theorem nonneg (δ : ℝ) (α : Index) (f : X → Mat) (x : X) : 0 ≤ kernel δ α f x :=
  mul_nonneg (Real.rpow_nonneg (Weighted.weight_pos x).le _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem zero (δ : ℝ) (α : Index) (f : X → Mat) (x : X) : kernel δ α (f-f) x = 0 := by
  have he (v : List X) : Sobolev.directional v (fun _ => (0:ℝ)) = fun _ => 0 := by
    induction v with
    | nil => rfl
    | cons h t ih => rw [Sobolev.directional,ih]; simp
  simp [kernel,classicalPartial,he]

theorem formula (m : ℕ) (δ : ℝ) (hf : ContDiffOn ℝ ∞ f (exterior r)) :
    weightedNorm (exterior r) m δ f ^ 2 =
      ∑ α : JetIndex m, outer r (kernel δ α.val f) := by
  rw [Weighted.weightedNorm_sq,Weighted.normSq_eq_integral]
  refine Finset.sum_congr rfl fun α _ => lintegral_congr_ae ?_
  have h := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  filter_upwards [ae_restrict_mem (exterior r).isOpen.measurableSet,
    Weighted.derivative_classical h (Weighted.mem_indices.mp α.property)] with x hx hd
  rw [hd,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Weighted.weight_pos x).le _),kernel,
    frobenius_norm_sq,Mixed.derivs_axis]
  have he (i j : Fin 3) : classicalPartial α.val (fun y => f y i j) x =
      Sobolev.directional (Sobolev.coordinateDirections α.val) f x i j :=
    partial_post (exterior r).isOpen hf (RicciCoordinates.coord i j) α.val hx
  simp only [he,sq_abs]

theorem end_formula (m : ℕ) (δ : ℝ)
    (ha : ∀ x ∈ exterior 1, ∀ i j, a x (i,j) = g x i j) :
    endSquare m δ a = ∑ α : JetIndex m, outer 1 (kernel δ α.val g) := by
  refine Finset.sum_congr rfl fun α _ => lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (exterior 1).isOpen.measurableSet] with x hx
  have he (i j : Fin 3) : Mixed.derivs axis α.val (fun y => a y (i,j)) x =
      classicalPartial α.val (fun y => g y i j) x := by
    rw [Mixed.derivs_axis]
    exact partial_congr (exterior 1).isOpen (f := fun y => a y (i,j)) (g := fun y => g y i j)
      (fun _ hy => ha _ hy i j) α.val hx
  simp only [kernel,he]

theorem tail (δ : ℝ) (α : Index) (he : EqOn g f (exterior (r+1+1))) :
    outer (r+1+1) (kernel δ α g) ≤ outer r (kernel δ α f) := by
  refine le_trans ?_ (Exterior.Continuity.outer_mono (by linarith : r ≤ r+1+1) _)
  apply le_of_eq
  refine setLIntegral_congr_fun (exterior (r+1+1)).isOpen.measurableSet ?_
  intro x hx
  have hh (i j : Fin 3) : classicalPartial α (fun y => g y i j) x =
      classicalPartial α (fun y => f y i j) x :=
    partial_congr (exterior (r+1+1)).isOpen (f := fun y => g y i j) (g := fun y => f y i j)
      (fun _ hy => congrArg (fun A : Mat => A i j) (he hy)) α hx
  simp only [kernel,hh]

theorem compare (m : ℕ) (δ : ℝ)
    (ha : ∀ x ∈ exterior 1, ∀ i j, a x (i,j) = g x i j)
    (he : EqOn g f (exterior (r+1+1))) (hf : ContDiffOn ℝ ∞ f (exterior r)) :
    endSquare m δ a ≤ localSq r m δ g + weightedNorm (exterior r) m δ f ^ 2 := by
  rw [end_formula m δ ha,formula m δ hf,localSq,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun α _ => (Exterior.Continuity.split 1 (r+1+1) _).trans
    (add_le_add le_rfl (tail δ α.val he))

end Shell
end Curvature.Restart.EndAtlas
