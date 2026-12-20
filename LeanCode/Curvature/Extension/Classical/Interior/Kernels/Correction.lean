import Curvature.Extension.Classical.Interior.Kernels.Compact
import Curvature.Extension.Classical.Interior.Representatives
import Curvature.Extension.Classical.Products

/-!
# Reassembling the correction and multiplying by the fixed shell cutoff

The first component is measured through order two and the second
through order one. Both constructions preserve the trace identity by
using the actual pointwise representative with values in `CorrectionValue`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior.Kernels

open Weighted
open scoped Radial.RightInverse

private theorem norm_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : Pair E F) : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [mul_nonneg (norm_nonneg u.fst) (norm_nonneg u.snd)]

theorem assemble_slots (v : X → CorrectionValue) (a : A Sym) (k : T Sym)
    (ha : a.repr =ᵐ[volume] first v) (hk : k.repr =ᵐ[volume] second v) :
    ∃ z : Correction, Represents z v ∧ ‖z‖ ≤ ‖a‖ + ‖k‖ := by
  let u : P := WithLp.toLp 2 (a,k)
  have he : u ∈ correctionSpace := by
    apply (mem_correctionSpace u).mpr
    apply ae_restrict_of_ae
    change ∀ᵐ x ∂volume, (entries (k.repr x).val).trace = 0
    filter_upwards [hk] with x hx
    rw [hx]
    exact ((mem_Sym0 _).mp (v x).snd.property).2
  exact ⟨⟨u,he⟩, ⟨ha,hk⟩, norm_pair u⟩

private def cutoffClass : A ℝ :=
  (smooth_member κ.smooth κ.support 2 (-1/2)).toSpace (orderedLayout 2)

private theorem cutoffClass_repr : cutoffClass.repr =ᵐ[volume] κ.toFun :=
  Radial.on_volume ((smooth_member κ.smooth κ.support 2 (-1/2)).repr_toSpace _)

private def act : ℝ →L[ℝ] Sym →L[ℝ] Sym :=
  ContinuousLinearMap.lsmul ℝ ℝ

private def actA : A Sym →L[ℝ] A Sym := mulAA act cutoffClass

private def actT : T Sym →L[ℝ] T Sym := mulAT act cutoffClass

private theorem opBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x b, ‖x‖ ≤ b → ‖L x‖ ≤ C * b :=
  ⟨‖L‖, norm_nonneg L, fun _ _ h => L.le_opNorm_of_le h⟩

private theorem boundA0 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : A F) b, ‖x‖ ≤ b →
      ‖mulAA (ContinuousLinearMap.lsmul ℝ ℝ) cutoffClass x‖ ≤ C * b :=
  opBound (F := A F) (mulAA (ContinuousLinearMap.lsmul ℝ ℝ) cutoffClass)

private theorem boundT0 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : T F) b, ‖x‖ ≤ b →
      ‖mulAT (ContinuousLinearMap.lsmul ℝ ℝ) cutoffClass x‖ ≤ C * b :=
  opBound (F := T F) (mulAT (ContinuousLinearMap.lsmul ℝ ℝ) cutoffClass)

private theorem boundA : ∃ C : ℝ, 0 ≤ C ∧ ∀ x b, ‖x‖ ≤ b → ‖actA x‖ ≤ C * b :=
  boundA0 Sym

private theorem boundT : ∃ C : ℝ, 0 ≤ C ∧ ∀ x b, ‖x‖ ≤ b → ‖actT x‖ ≤ C * b :=
  boundT0 Sym

def cutoffCost : ℝ := boundA.choose + boundT.choose

theorem cutoffCost_nonneg : 0 ≤ cutoffCost :=
  add_nonneg boundA.choose_spec.1 boundT.choose_spec.1

theorem cutoff_class {v : X → CorrectionValue} {z : Correction} (hr : Represents z v) :
    ∃ w : Correction, Represents w (κ.toFun • v) ∧ ‖w‖ ≤ cutoffCost * ‖z‖ := by
  have ha : (actA z.val.fst).repr =ᵐ[volume] first (κ.toFun • v) := by
    refine (mulAA_repr act cutoffClass z.val.fst).trans ?_
    filter_upwards [hr.1, cutoffClass_repr] with x hx hy
    rw [hx, hy]
    rfl
  have hk : (actT z.val.snd).repr =ᵐ[volume] second (κ.toFun • v) := by
    refine (mulAT_repr act cutoffClass z.val.snd).trans ?_
    filter_upwards [hr.2, cutoffClass_repr] with x hx hy
    rw [hx, hy]
    rfl
  obtain ⟨w, hw, hn⟩ := assemble_slots _ _ _ ha hk
  refine ⟨w, hw, hn.trans ?_⟩
  rw [cutoffCost, add_mul]
  exact add_le_add (boundA.choose_spec.2 z.val.fst ‖z‖ (WithLp.norm_fst_le _ z.val))
    (boundT.choose_spec.2 z.val.snd ‖z‖ (WithLp.norm_snd_le _ z.val))

theorem cutoff_extends {v : X → CorrectionValue} {z : Correction} (hv : ContDiff ℝ ∞ v)
    (hr : Represents z v) : Extends (closure (shellD : Set X)) v (cutoffCost * ‖z‖) := by
  obtain ⟨w, hw, hn⟩ := cutoff_class hr
  refine ⟨w, hn, κ.toFun • v, κ.smooth.smul hv, κ.compact.smul_right, hw, ?_⟩
  filter_upwards [κ.plateau] with x hx
  change κ.toFun x • v x = v x
  rw [hx, one_smul]

theorem classical_extension (v : X → CorrectionValue)
    (hv : ContDiff ℝ ∞ v) (ht : tsupport v ⊆ (shellG : Set X)) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ l : ℕ, l ≤ 2 → ∀ x ∈ tsupport v, ‖iteratedFDeriv ℝ l (first v) x‖ ≤ C)
    (h₂ : ∀ l : ℕ, l ≤ 1 → ∀ x ∈ tsupport v, ‖iteratedFDeriv ℝ l (second v) x‖ ≤ C) :
    ∃ z : Correction, Represents z v ∧
      ‖z‖ ≤ (orderedCost 2 (-1/2) + orderedCost 1 (-3/2)) * C := by
  have ha : ContDiff ℝ ∞ (first v) := firstL.contDiff.comp hv
  have hk : ContDiff ℝ ∞ (second v) := secondL.contDiff.comp hv
  have hta : tsupport (first v) ⊆ tsupport v := tsupport_comp_subset (map_zero firstL) v
  have htk : tsupport (second v) ⊆ tsupport v := tsupport_comp_subset (map_zero secondL) v
  have hm := smooth_member ha (hta.trans ht) 2 (-1/2)
  have hn := smooth_member hk (htk.trans ht) 1 (-3/2)
  obtain ⟨z, hz, hb⟩ := assemble_slots v (hm.toSpace (orderedLayout 2))
    (hn.toSpace (orderedLayout 1)) (Radial.on_volume (hm.repr_toSpace _))
    (Radial.on_volume (hn.repr_toSpace _))
  refine ⟨z, hz, hb.trans ?_⟩
  rw [add_mul]
  refine add_le_add ?_ ?_
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (orderedCost_nonneg _ _) hC)).mp
    exact hm.ordered_norm.trans_le (smooth_bound ha (hta.trans ht) hC
      (fun l hl x hx => h₁ l hl x (hta hx)) _)
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (orderedCost_nonneg _ _) hC)).mp
    exact hn.ordered_norm.trans_le (smooth_bound hk (htk.trans ht) hC
      (fun l hl x hx => h₂ l hl x (htk hx)) _)

end Curvature.Extension.Classical.Interior.Kernels
