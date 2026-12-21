import Curvature.Weighted.Anchored.Regularity.Local

/-!
# Differentiating the first-order equations in compact tests

A differentiated curl-free column is curl-free by commutation of
weak partials. The differentiated divergence-free flux acquires one
term from differentiating the smooth coefficient.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Anchored.Regularity

open Sobolev Mixed
open Elliptic (Mat)
open Elliptic.DifferenceQuotient (coord matrixAction applyField WeakDivergence local_hessian)
variable {m : ℕ} {U F : X → X} {q : X → Mat}

theorem derivative_entry (hu : LocalSobolev ⊤ 1 U) (i j : Fin 3) :
    HasWeakDeriv volume ⊤ [axis j] (fun x => U x i) (fun x => d j U x i) :=
  (hu.first_weak j).postcomp (EuclideanSpace.proj i)

theorem derivative_curl (hu : LocalSobolev ⊤ 2 U) (hc : CurlFree U) (k : Fin 3) :
    CurlFree (d k U) := by
  have hh (i j : Fin 3) : HasWeakDeriv volume ⊤ [axis k] (fun x => gradient ⊤ U x i j)
      (fun x => gradient ⊤ (d k U) x i j) := by
    have hu' := hu.of_le (by decide : 1 ≤ 2)
    exact (derivative_entry hu' j i).of_append
      (((derivative_entry hu' j k).append
        (derivative_entry (hu.first_derivative k) j i)).perm (List.Perm.swap _ _ []))
  intro i j
  have he := (hh i j).eq_of_source (hh j i) (ae_restrict_of_ae (hc i j))
  rwa [Opens.coe_top,Measure.restrict_univ] at he

theorem derivative_apply (hq : ContDiff ℝ ∞ q) (hu : LocalSobolev ⊤ 1 U) (i k : Fin 3) :
    HasWeakDeriv volume ⊤ [axis k] (fun x => euclideanOperator (q x) (U x) i)
      (fun x => euclideanOperator (q x) (d k U x) i +
        euclideanOperator (coord k q x) (U x) i) := by
  simp only [matrix_apply,← Finset.sum_add_distrib]
  apply HasWeakDeriv.finset_sum (u := fun j x => q x i j * U x j)
    (w := fun j x => q x i j * d k U x j + coord k q x i j * U x j)
  intro j _
  have hh := (derivative_entry hu j k).mul_cutoff (entry_smooth hq i j).contDiffOn
  simpa only [smul_eq_mul,entry_deriv hq] using hh

theorem derivative_flux (hq : ContDiff ℝ ∞ q) (hu : LocalSobolev ⊤ 1 U)
    (hf : LocalSobolev ⊤ 1 F) (i k : Fin 3) :
    HasWeakDeriv volume ⊤ [axis k] (fun x => flux q U F x i)
      (fun x => flux q (d k U) (correction q U F k) x i) := by
  simp only [correction,flux,PiLp.add_apply]
  simpa only [add_assoc] using (derivative_apply hq hu i k).add (derivative_entry hf i k)

theorem noDiv_derivative {H K : X → X} {k : Fin 3} (h : NoDiv H)
    (hd : ∀ i, HasWeakDeriv volume ⊤ [axis k] (fun x => H x i) (fun x => K x i)) :
    NoDiv K := by
  intro φ
  have hp (i : Fin 3) : (∫ x, fderiv ℝ φ x (axis i) * K x i) =
      -(∫ x, fderiv ℝ (testD [axis k] φ) x (axis i) * H x i) := by
    have hh := (hd i).equation (testD [axis i] φ)
    rw [← testD_append,show [axis k] ++ [axis i] = [axis k,axis i] from rfl,
      testD_perm (List.Perm.swap _ _ []) φ] at hh
    simpa only [List.length_singleton,pow_one,neg_one_mul,smul_eq_mul,testD_cons,testD_nil] using hh
  simp only [hp,Finset.sum_neg_distrib,h (testD [axis k] φ),neg_zero]

theorem differentiated (hq : ContDiff ℝ ∞ q) (hu : LocalSobolev ⊤ 1 U)
    (hf : LocalSobolev ⊤ 1 F) (h : NoDiv (flux q U F)) (k : Fin 3) :
    NoDiv (flux q (d k U) (correction q U F k)) :=
  noDiv_derivative h (fun i => derivative_flux hq hu hf i k)

theorem weak_gradient (hu : LocalSobolev ⊤ 1 U) (hc : CurlFree U) (j : Fin 3) :
    HasWeakGradient ⊤ (fun x => U x j) (d j U) :=
  ⟨(derivative_entry hu j j).source,fun i =>
    (derivative_entry hu j i).congr EventuallyEq.rfl (ae_restrict_of_ae (hc i j))⟩

end Curvature.Weighted.Anchored.Regularity
