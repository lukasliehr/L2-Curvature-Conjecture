import Curvature.Elliptic.DifferenceQuotient.Energy
import Curvature.Weighted.WeakCalculus.Partial
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Differentiating a smooth divergence

Part 3, Lemma 11.30, Step 2. Only the coefficient on the open domain
is used. The two integrations by parts are applied to a compact test
there, and the derivatives commute on that test.
-/

open Filter MeasureTheory Set TopologicalSpace Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient

open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K : Set (Domain d)} {x : Domain d}
    {f g η : Domain d → ℝ} {q : Domain d → Coefficient d}

def coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : Domain d → E) (x : Domain d) : E := fderiv ℝ f x (axis j)

def gradient (f : Domain d → ℝ) (x : Domain d) : Domain d :=
  WithLp.toLp 2 (fun i ↦ coord i f x)

def row (j : Fin d) (f : Domain d → ℝ) : Domain d → Domain d :=
  gradient (coord j f)

def hessian (f : Domain d → ℝ) (x : Domain d) : Gradient d (Domain d) :=
  WithLp.toLp 2 (fun j ↦ row j f x)

def divergence (F : Domain d → Domain d) (x : Domain d) : ℝ :=
  ∑ i, (coord i F x) i

def flux (q : Domain d → Coefficient d) (f : Domain d → ℝ) (x : Domain d) : Domain d :=
  euclideanOperator (q x) (gradient f x)

theorem coord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain d → E} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (coord j f) :=
  (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem coord_smoothOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain d → E} (hf : ContDiffOn ℝ ∞ f Ω) (j : Fin d) :
    ContDiffOn ℝ ∞ (coord j f) Ω :=
  (hf.fderiv_of_isOpen Ω.isOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

theorem gradient_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
  (contDiff_piLp 2).mpr fun i ↦ coord_smooth hf i

theorem row_smooth (hf : ContDiff ℝ ∞ f) (j : Fin d) : ContDiff ℝ ∞ (row j f) :=
  gradient_smooth (coord_smooth hf j)

theorem hessian_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (hessian f) :=
  (contDiff_piLp 2).mpr fun i ↦ row_smooth hf i

theorem coord_entry {F : Domain d → Domain d} (hf : DifferentiableAt ℝ F x) (i j : Fin d) :
    coord j (fun z ↦ F z i) x = coord j F x i := by
  let L : Domain d →L[ℝ] ℝ := EuclideanSpace.proj i
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv (axis j)

theorem coord_gradient (hf : ContDiff ℝ ∞ f) (x : Domain d) (j : Fin d) :
    coord j (gradient f) x = row j f x := by
  apply PiLp.ext
  intro i
  rw [← coord_entry ((gradient_smooth hf).differentiable (by simp) x)]
  have he := directional_perm (j := 2) isOpen_univ
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
    (by simp) (List.Perm.swap (axis i) (axis j) []) (mem_univ x)
  exact he

def matrixAction (d : ℕ) : Coefficient d →L[ℝ] Domain d →L[ℝ] Domain d :=
  ((LinearMap.toContinuousLinearMap.trans
    (LinearEquiv.refl ℝ (Domain d →L[ℝ] Domain d))).comp
      Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap

theorem flux_smooth (hq : ContDiffOn ℝ ∞ q Ω) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (flux q f) Ω :=
  ((matrixAction d).contDiff.comp_contDiffOn hq).clm_apply (gradient_smooth hf).contDiffOn

theorem coord_flux (hq : ContDiffOn ℝ ∞ q Ω) (hf : ContDiff ℝ ∞ f) (hx : x ∈ Ω) (j : Fin d) :
    coord j (flux q f) x =
      euclideanOperator (q x) (row j f x) + euclideanOperator (coord j q x) (gradient f x) := by
  have hd := ((hq.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hg := ((gradient_smooth hf).differentiable (by simp) x).hasFDerivAt
  rw [← coord_gradient hf]
  exact DFunLike.congr_fun ((matrixAction d).hasFDerivAt_of_bilinear hd hg).fderiv (axis j)

theorem divergence_smooth {F : Domain d → Domain d} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiffOn ℝ ∞ (divergence F) Ω := by
  unfold divergence
  exact ContDiffOn.sum fun i _ ↦ (contDiffOn_piLp 2).mp (coord_smoothOn hF i) i

private theorem interchange {F : Domain d → Domain d} (hF : ContDiffOn ℝ ∞ F Ω)
    (ψ : 𝓓(Ω, ℝ)) (i j : Fin d) :
    (∫ x, coord j F x i * coord i ψ x) = ∫ x, coord i F x i * coord j ψ x := by
  let w := fun x ↦ F x i
  have hw : ContDiffOn ℝ 1 w Ω := ((contDiffOn_piLp 2).mp hF i).of_le (by simp)
  have he (k l : Fin d) :
      (∫ x, coord k F x i * coord l ψ x) = - ∫ x, testD [axis k,axis l] ψ x * w x := by
    have hh := (hasWeakDeriv_of_contDiffOn (μ := volume) hw (axis k)).equation (testD [axis l] ψ)
    simp only [List.length_singleton, pow_one, neg_one_mul, smul_eq_mul] at hh
    refine Eq.trans ?_ hh
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    have hl : testD [axis l] ψ x = coord l ψ x := by rw [testD_cons, testD_nil]; rfl
    have hk : fderiv ℝ w x (axis k) * coord l ψ x = coord k F x i * coord l ψ x := by
      by_cases hx : x ∈ Ω
      · exact congrArg (· * coord l ψ x)
          (coord_entry ((hF.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)) i k)
      · have hz : coord l ψ x = 0 := by
          rw [← hl]
          exact image_eq_zero_of_notMem_tsupport (fun hm ↦ hx ((testD [axis l] ψ).tsupport_subset hm))
        rw [hz, mul_zero, mul_zero]
    dsimp only
    rw [hl, mul_comm (coord l ψ x), hk]
  rw [he j i, he i j, testD_perm (List.Perm.swap _ _ []) ψ]

theorem differentiated_divergence {F : Domain d → Domain d} (hF : ContDiffOn ℝ ∞ F Ω)
    (ψ : 𝓓(Ω, ℝ)) (hψ : tsupport ψ ⊆ K) (hK : IsCompact K) (hsub : K ⊆ Ω) (j : Fin d) :
    (∫ x in K, ⟪coord j F x, gradient ψ x⟫) =
      ∫ x in K, divergence F x * coord j ψ x := by
  have hh (i k l : Fin d) :
      IntegrableOn (fun x ↦ coord k F x i * coord l ψ x) K :=
    ((((contDiffOn_piLp 2).mp (coord_smoothOn hF k) i).continuousOn.mono hsub).mul
      (coord_smooth ψ.contDiff l).continuous.continuousOn).integrableOn_compact hK
  have he (i k l : Fin d) : (∫ x in K, coord k F x i * coord l ψ x) =
      ∫ x, coord k F x i * coord l ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : coord l ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψ (tsupport_fderiv_apply_subset ℝ _ hm)))
    rw [hz, mul_zero]
  simp only [PiLp.inner_apply, Real.inner_apply, divergence, Finset.sum_mul]
  change (∫ x in K, ∑ i, coord j F x i * coord i ψ x) = _
  rw [integral_finsetSum _ (fun i _ ↦ hh i j i), integral_finsetSum _ (fun i _ ↦ hh i i j)]
  exact Finset.sum_congr rfl fun i _ ↦ (he i j i).trans ((interchange hF ψ i j).trans (he i i j).symm)

end Curvature.Elliptic.DifferenceQuotient
