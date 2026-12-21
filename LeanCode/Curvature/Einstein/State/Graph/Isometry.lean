import Curvature.Einstein.State.Basic
import Curvature.Einstein.WeakJets
import Curvature.Sobolev.RealOperators
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A finite Hilbert graph for integer Sobolev classes

For `st:fd029-3:state` and `st:fd029-3:jet-products`, the weak
partial derivatives give a finite tuple of L² classes. Weight each
slot by the square root of the multinomial coefficient in the exact
Fourier norm formula. The resulting graph map is an isometry, and
its Hilbert adjoint recovers the Sobolev class on the whole graph.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration.Graph
open Sobolev (axis MultiIndex Hs L2Class indices coefficient HasWeakPartial)
open Weighted (JetIndex)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} {α : MultiIndex 3}

def part (m : ℕ) (α : MultiIndex 3) : Order V m →L[ℝ] L2Class 3 V :=
  if ha : α ∈ indices 3 m then
    (Hs.realPhysical (sub_nonneg.mpr (Nat.cast_le.mpr (Sobolev.mem_indices.mp ha)))).comp
      (Hs.derivativeOp (E := V) m α)
  else 0

theorem weak (ha : α ∈ indices 3 m) (w : Order V m) :
    HasWeakPartial ⊤ α (Hs.realPhysical (Nat.cast_nonneg m) w) (part m α w) := by
  rw [part,dif_pos ha]
  exact Hs.derivativeOp_weak _ _ _ _

theorem represents (ha : α ∈ indices 3 m) {w : Order V m} {f : Domain → V}
    (hs : ContDiff ℝ ∞ f)
    (hw : (Hs.realPhysical (Nat.cast_nonneg m) w : Domain → V) =ᵐ[volume] f) :
    (part m α w : Domain → V) =ᵐ[volume] Mixed.derivs axis α f := by
  have hc : ContDiffOn ℝ m f (⊤ : Weighted.Region) :=
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
  have hd := (weak_jets hc).2.1 (⟨α,ha⟩ : JetIndex m)
  rw [Mixed.derivs_axis]
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
    ((weak ha w).congr (ae_restrict_of_ae hw) EventuallyEq.rfl).unique hd.1

abbrev Tuple (V : Type*) [NormedAddCommGroup V] (m : ℕ) :=
  PiLp 2 (fun _ : JetIndex m => L2Class 3 V)

def weight (m : ℕ) (α : MultiIndex 3) := Real.sqrt (coefficient m α)

def scale (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ) :
    (JetIndex m → L2Class 3 V) →L[ℝ] Tuple V m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : JetIndex m => L2Class 3 V)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α => weight m α.val • ContinuousLinearMap.proj α)

def encode (m : ℕ) : Order V m →L[ℝ] Tuple V m :=
  (scale V m).comp (ContinuousLinearMap.pi fun α => part m α.val)

theorem encode_apply (w : Order V m) (α : JetIndex m) :
    encode m w α = weight m α.val • part m α.val w := rfl

theorem norm_encode (w : Order V m) : ‖encode m w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,
    Hs.real_integer_norm_sq (g := fun α => part m α w) (fun _ ha => weak ha w),
    ← Finset.sum_coe_sort (indices 3 m)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [encode_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,weight,Real.sq_sqrt (by positivity)]

/-- A bounded reconstruction on arbitrary tuples whose value on
the graph is fixed by the exact Fourier identity. -/
def decode (m : ℕ) : (JetIndex m → L2Class 3 V) →L[ℝ] Order V m :=
  (encode (V := V) m).adjoint.comp (scale V m)

theorem decode_part (w : Order V m) :
    decode m (fun α : JetIndex m => part m α.val w) = w := by
  have he := ((encode (V := V) m).norm_map_iff_adjoint_comp_self).mp norm_encode
  exact DFunLike.congr_fun he w

theorem decode_represents {w : Order V m} {f : Domain → V} (hs : ContDiff ℝ ∞ f)
    (hw : (Hs.realPhysical (Nat.cast_nonneg m) w : Domain → V) =ᵐ[volume] f)
    (v : JetIndex m → L2Class 3 V)
    (hv : ∀ α, (v α : Domain → V) =ᵐ[volume] Mixed.derivs axis α.val f) :
    decode m v = w := by
  have he : v = fun α => part m α.val w :=
    funext fun α => Lp.ext ((hv α).trans (represents α.property hs hw).symm)
  rw [he,decode_part]

end Curvature.Einstein.Iteration.Graph
