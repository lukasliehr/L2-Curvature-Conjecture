import Curvature.Registration.Prefix.Trace.Patch
import Curvature.Registration.Prefix.Jets.Norms
import Curvature.Calculus.Overlap
import Curvature.Registration.Prefix.Induction.Sums

/-!
# Adding the two actual cap sizes

For `jet:trace`, use the overlap bound on the transported family
separately at each order. The sequence estimates work with infinite
entries and also with an empty family.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace JetTrace
open Sequence (ellTwo)

theorem ell_bound {ι : Type*} {a b : ι → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ i, a i ≤ c * b i) : ellTwo a ≤ c * ellTwo b :=
  (Prefix.Induction.ell_mono h).trans_eq (Prefix.Induction.ell_scale c b)

end JetTrace

namespace Family.Registered

open Sequence (ellTwo)
open JetTrace
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    {ι : Type*} (P : Registered W F A ι)
attribute [local instance] Temporal.Space.leaf_countable

theorem jetPatch_sum (q : ℕ) :
    ellTwo (fun i => (P.I i).jetPatch q) ≤ ENNReal.ofReal (√F.N) *
      eLpNorm ((W.scaledLeaf W.a W.scale).WLength q) 2 (W.leafVolume W.a) := by
  letI := P.index
  have hh : (∑' i, ∫⁻ x in (P.I i).G.U, W.leafSq W.a q x ∂W.leafVolume W.a)
      ≤ F.N * ∫⁻ x, W.leafSq W.a q x ∂W.leafVolume W.a :=
    lintegral_overlap_ncard _ (W.leafSq_measurable W.a q)
      (fun i => (P.I i).open_U.measurableSet) P.overlap.transported
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [Prefix.Induction.ell_square,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  simp only [StripWindow.leafSq,Family.integral_sq] at hh
  exact hh

theorem J_sum {p : ℕ} (hp : 1 ≤ p) :
    ellTwo (fun i => (P.I i).J p) ≤ ENNReal.ofReal (√F.N) * W.jetSize p W.a := by
  letI := P.index
  refine (Sequence.square_sum (a := fun i => (P.I i).jetPatch (p-1))
    (b := fun i => (P.I i).jetPatch p) (fun _ => le_rfl)).trans
    ((add_le_add (P.jetPatch_sum _) (P.jetPatch_sum _)).trans ?_)
  rw [← mul_add,StripWindow.jetSize,Finset.sum_range_succ]
  apply mul_le_mul_right
  exact add_le_add (Finset.single_le_sum_of_canonicallyOrdered
    (f := fun i => eLpNorm ((W.scaledLeaf W.a W.scale).WLength i) 2 (W.leafVolume W.a))
    (Finset.mem_range.mpr (by omega : p-1 < p))) le_rfl

end Family.Registered
end Curvature.Registration
