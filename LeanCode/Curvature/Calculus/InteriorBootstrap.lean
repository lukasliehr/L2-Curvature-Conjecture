import Curvature.Calculus.InteriorBootstrap.Gain

/-!
# Interior bootstrap with smooth coefficients

Lemma 6.30 (`st:fd006-1:interior-bootstrap`). The result holds on
any open spatial set, in particular on every open ball. The unique
representative solves the divergence equation at each point.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Calculus.InteriorBootstrap
open Sobolev Mixed Weighted
open Elliptic.DifferenceQuotient (Coefficient coord coord_smoothOn applyField WeakDivergence local_hessian)


variable {Ω : Region} {m : ℕ} {u v f A b : X → ℝ} {F G : X → X}
    {q : X → Coefficient 3}

theorem classical_divergence (hF : ContDiffOn ℝ ∞ F Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (h : WeakDivergence Ω F f) :
    EqOn (Elliptic.DifferenceQuotient.divergence F) f Ω := by
  have he (i : Fin 3) : LocalSobolev Ω 1 (fun x => F x i) :=
    classical_localSobolev (((contDiffOn_piLp 2).mp hF i).of_le (by simp))
  have hl : LocalL2 Ω f := fun _ h hK => memLp_two_of_continuousOn hf.continuousOn h hK
  have ha := ((weak_iff (fun i => (he i).localL2)).mp h).ae he hl
  have hd (i : Fin 3) : part Ω i (fun x => F x i) =ᵐ[vol Ω] fun x => coord i F x i :=
    ((he i).first_weak i).unique
      ((hasWeakDeriv_of_contDiffOn (hF.of_le (by simp)) (axis i)).postcomp (EuclideanSpace.proj i))
  have hh : div Ω F =ᵐ[vol Ω] Elliptic.DifferenceQuotient.divergence F := by
    filter_upwards [ae_all_iff.mpr hd] with x hx using Finset.sum_congr rfl fun i _ => hx i
  exact Measure.eqOn_of_ae_eq (hh.symm.trans ha)
    (Elliptic.DifferenceQuotient.divergence_smooth hF).continuousOn hf.continuousOn
    (by rw [Ω.isOpen.interior_eq]; exact subset_closure)

theorem equation (hq : ContDiffOn ℝ ∞ q Ω)
    (hA : ContDiffOn ℝ ∞ A Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hu : LocalSobolev Ω 1 u)
    (h : WeakDivergence Ω (flux Ω q u) (fun x => A x * u x + b x))
    (hv : ContDiffOn ℝ ∞ v Ω) (he : v =ᵐ[vol Ω] u) :
    ∀ x ∈ Ω, Elliptic.DifferenceQuotient.divergence
      (Elliptic.DifferenceQuotient.flux q v) x = A x * v x + b x := by
  have hh : ContDiffOn ℝ ∞ (Elliptic.DifferenceQuotient.gradient v) Ω :=
    (contDiffOn_piLp 2).mpr fun i => coord_smoothOn hv i
  have hf : ContDiffOn ℝ ∞ (Elliptic.DifferenceQuotient.flux q v) Ω :=
    ((Elliptic.DifferenceQuotient.matrixAction 3).contDiff.comp_contDiffOn hq).clm_apply hh
  have hg : Weighted.gradient Ω u =ᵐ[vol Ω] Elliptic.DifferenceQuotient.gradient v :=
    hu.gradient_unique ⟨hu.localL2.locallyIntegrable,fun i =>
      (hasWeakDeriv_of_contDiffOn (hv.of_le (by simp)) (axis i)).congr he EventuallyEq.rfl⟩
  apply classical_divergence hf ((hA.mul hv).add hb)
  intro φ
  refine Eq.trans (integral_congr_ae ?_) ((h φ).trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hg] with x hx
    simp only [flux,applyField,hx,Elliptic.DifferenceQuotient.flux]
  · filter_upwards [he] with x hx
    rw [hx]

theorem interior_bootstrap (hq : ContDiffOn ℝ ∞ q Ω) (hp : ∀ x ∈ Ω, (q x).PosDef)
    (hA : ContDiffOn ℝ ∞ A Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hu : LocalSobolev Ω 1 u)
    (h : WeakDivergence Ω (applyField q (Weighted.gradient Ω u)) (fun x => A x * u x + b x)) :
    ∃ v, ContDiffOn ℝ ∞ v Ω ∧ v =ᵐ[vol Ω] u ∧
      (∀ x ∈ Ω, Elliptic.DifferenceQuotient.divergence
        (Elliptic.DifferenceQuotient.flux q v) x = A x * v x + b x) ∧
      ∀ w, ContDiffOn ℝ ∞ w Ω → w =ᵐ[vol Ω] u → EqOn w v Ω := by
  obtain ⟨v,hv,he,huniq⟩ := representative hq hp hA hb hu h
  exact ⟨v,hv,he,equation hq hA hb hu h hv he,huniq⟩

end Curvature.Calculus.InteriorBootstrap
