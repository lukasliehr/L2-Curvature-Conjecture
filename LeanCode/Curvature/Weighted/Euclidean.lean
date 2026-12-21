import Curvature.Weighted.Euclidean.Classes

/-!
# Euclidean scalar inverse at the central weight

Part 3, `sc:weighted-elliptic:euclidean`. The two bounds for the
ordered norms are stated explicitly on the a.e. classes. The same
bounds hold for the existing multi-index Hilbert spaces, so the
inverse is also available as a continuous linear map on those spaces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Weighted.Euclidean

open Elliptic.QuotientEnergy (n₂)

def isomorphism : DomainSpace ≃L[ℝ] TargetSpace :=
  ContinuousLinearEquiv.ofBijective operator (LinearMap.ker_eq_bot.mpr operator_injective)
    (LinearMap.range_eq_top.mpr operator_surjective)

def inverse : TargetSpace →L[ℝ] DomainSpace := isomorphism.symm.toContinuousLinearMap

theorem operator_inverse (f : TargetSpace) : operator (inverse f) = f :=
  isomorphism.apply_symm_apply f

theorem inverse_operator (u : DomainSpace) : inverse (operator u) = u :=
  isomorphism.symm_apply_apply u

theorem inverse_eq (f : TargetSpace) :
    (fun x => ∑ i, hessian ⊤ (Hs.repr (inverse f)) x i i) =ᵐ[volume] Hs.repr f := by
  have he := (operator_eq (inverse f)).symm
  rw [operator_inverse] at he
  exact he

theorem unique (f : TargetSpace) :
    ∃! u : DomainSpace, laplace (Hs.repr u) =ᵐ[volume] Hs.repr f := by
  refine ⟨inverse f,inverse_eq f,fun u hu => operator_injective ?_⟩
  rw [operator_inverse]
  exact Hs.ext (ae_restrict_of_ae ((operator_eq u).trans hu))

theorem inverse_ordered_bound (f : TargetSpace) :
    ellipticNorm 2 (-1/2) (Hs.repr (inverse f)) ≤ 7 * ellipticNorm 0 (-5/2) (Hs.repr f) := by
  have h := estimate (Hs.mem (inverse f))
  have he : weight • laplace (Hs.repr (inverse f)) =ᵐ[volume] weight • Hs.repr f :=
    (inverse_eq f).mono fun x hx => congrArg (weight x • ·) hx
  rw [eLpNorm_congr_ae he] at h
  rwa [source_ordered]

theorem inverse_bound : ‖inverse‖ ≤ 7 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have h := (ordered_weight_comparison (Hs.localSobolev (inverse f)) (-1/2)).1.trans
    (inverse_ordered_bound f)
  rw [source_ordered,← source_norm] at h
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (Hs.mem f).2.ne) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hb
  rwa [Hs.norm_eq,Hs.norm_eq]

theorem operator_ordered_bound (u : DomainSpace) :
    ellipticNorm 0 (-5/2) (Hs.repr (operator u)) ≤
      ENNReal.ofReal (√3) * ellipticNorm 2 (-1/2) (Hs.repr u) := by
  rw [source_ordered,← source_norm]
  have h := laplace_norm_le u
  change ‖operator u‖ ≤ _ at h
  rw [Hs.norm_eq,Hs.norm_eq] at h
  apply le_trans _ (mul_le_mul_right (ordered_weight_comparison (Hs.localSobolev u) (-1/2)).1 _)
  rw [← ENNReal.toReal_le_toReal (Hs.mem (operator u)).2.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Hs.mem u).2.ne),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact h

theorem operator_estimate {u : X → ℝ} (hu : MemWeighted ⊤ 2 (-1/2) u) :
    ellipticNorm 0 (-5/2) (laplace u) ≤ ENNReal.ofReal (√3) * ellipticNorm 2 (-1/2) u := by
  let v := hu.toHs ℝ
  have hv : Hs.repr v =ᵐ[volume] u := by rw [← vol_top]; exact hu.repr_toHs ℝ
  have he := (operator_eq v).trans (laplace_congr (Hs.localSobolev v) hv)
  have h := operator_ordered_bound v
  rwa [(Hs.localSobolev _).ellipticNorm_congr he,(Hs.localSobolev v).ellipticNorm_congr hv] at h

/-- All three statements with precisely the ordered norms. -/
theorem euclidean :
    (∀ u : DomainSpace, ellipticNorm 0 (-5/2) (Hs.repr (operator u)) ≤
      ENNReal.ofReal (√3) * ellipticNorm 2 (-1/2) (Hs.repr u)) ∧
    (∀ f : TargetSpace, ∃! u : DomainSpace, laplace (Hs.repr u) =ᵐ[volume] Hs.repr f) ∧
    ∀ u : DomainSpace, ellipticNorm 2 (-1/2) (Hs.repr u) ≤
      7 * ellipticNorm 0 (-5/2) (Hs.repr (operator u)) :=
  ⟨operator_ordered_bound,unique,fun u => by
    simpa only [inverse_operator] using inverse_ordered_bound (operator u)⟩

end Curvature.Weighted.Euclidean
