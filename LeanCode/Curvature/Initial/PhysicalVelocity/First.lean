import Curvature.Initial.PhysicalVelocity.Basic
import Curvature.Sobolev.HomogeneousConvolution.LowerDerivative

/-!
# Recovering the H¹ representative

For `st:physical-metric:word-transfer:estimate`, the classical
partials of a C¹ output give all the order-one weak derivatives.
Use the Fourier membership criterion and identify the three
components of the homogeneous gradient by uniqueness.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Space)
open Sobolev (Hs L2Class axis HasWeakDeriv HasL2Partials)
open FIO.Homogeneous (First component component_weak)
open Inversion.Classes (energy energy_value)

variable {v : Space → ℂ} {B C : ℝ}

def spatialPartial (v : Space → ℂ) (j : I) (x : Space) := fderiv ℝ v x (axis j)

theorem partial_weak (hv : ContDiff ℝ 1 v) (j : I) :
    HasWeakDeriv volume ⊤ [axis j] v (spatialPartial v j) :=
  Sobolev.hasWeakDeriv_of_contDiffOn hv.contDiffOn _

theorem represents (hv : ContDiff ℝ 1 v) (hv₂ : MemLp v 2 volume)
    (hd : ∀ i, MemLp (spatialPartial v i) 2 volume) :
    ∃ u : First, ⇑(Hs.physical zero_le_one u) =ᵐ[volume] v := by
  let f := hv₂.toLp v
  have hh : HasL2Partials 1 f := by
    intro α hα
    have hl := Sobolev.mem_indices.mp hα
    unfold Sobolev.HasWeakPartial
    rcases Nat.eq_zero_or_pos (∑ i, α i) with h|h
    · have he := List.eq_nil_of_length_eq_zero ((Sobolev.coordinateDirections_length α).trans h)
      rw [he]
      exact ⟨f,HasWeakDeriv.refl (((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn _)⟩
    obtain ⟨j,hj⟩ := Extension.Radial.Dyadic.axis_of_length_one (γ := α) (by omega)
    rw [hj]
    exact ⟨_,(partial_weak hv j).congr (ae_restrict_of_ae hv₂.coeFn_toLp.symm)
      (ae_restrict_of_ae (hd j).coeFn_toLp.symm)⟩
  have he (s : ℝ) (hs : 0 ≤ s) (h : s = ((1 : ℕ) : ℝ)) :
      f ∈ Set.range (Hs.physical hs) := by
    subst s
    exact (Hs.mem_integer_iff 1 f).mpr hh
  obtain ⟨u,hu⟩ := he 1 zero_le_one Nat.cast_one.symm
  exact ⟨u,by rw [hu]; exact hv₂.coeFn_toLp⟩

theorem energy_partial (hv : ContDiff ℝ 1 v) {u : First}
    (hu : ⇑(Hs.physical zero_le_one u) =ᵐ[volume] v) (j : I) :
    ⇑(component j (energy u)) =ᵐ[volume] spatialPartial v j := by
  have he := (component_weak j (energy u)).congr (ae_restrict_of_ae (energy_value hu).1)
    EventuallyEq.rfl
  simpa using he.unique (partial_weak hv j)

theorem realize (hv : ContDiff ℝ 1 v) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h₀ : eLpNorm v 2 volume ≤ ENNReal.ofReal B)
    (h₁ : ∀ j, eLpNorm (spatialPartial v j) 2 volume ≤ ENNReal.ofReal C) :
    ∃ u : First, ⇑(Hs.physical zero_le_one u) =ᵐ[volume] v ∧
      ‖Hs.physical zero_le_one u‖ ≤ B ∧ ‖(energy u).gradient‖ ≤ 3 * C := by
  have hm (j : I) : Continuous (spatialPartial v j) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨u,hu⟩ := represents hv
    ⟨hv.continuous.aestronglyMeasurable,h₀.trans_lt ENNReal.ofReal_lt_top⟩
    (fun i => ⟨(hm i).aestronglyMeasurable,(h₁ i).trans_lt ENNReal.ofReal_lt_top⟩)
  refine ⟨u,hu,?_,?_⟩
  · rwa [← eLpNorm_congr_ae hu,← Lp.enorm_def,← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff hb] at h₀
  have h (j : I) : ‖component j (energy u)‖ ≤ C := by
    have he := h₁ j
    rwa [← eLpNorm_congr_ae (energy_partial hv hu j),← Lp.enorm_def,← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff hc] at he
  rw [(energy u).norm_gradient]
  apply le_of_sq_le_sq _ (by positivity)
  rw [FIO.Homogeneous.norm_sq]
  refine (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg C]

end Curvature.Initial.PhysicalVelocity
