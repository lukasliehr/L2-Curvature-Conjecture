import Curvature.Heat.WeakGradient.Components.Weak
import Curvature.Heat.WeakGradient.Convergence
import Curvature.Measure.Mollifier.Product
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Weak product rule in the closed form domain

Lemma 22.11(5) (`st:heat-a:form-domain`). Pairing with a compact test
reduces the product rule to uniqueness of ordinary weak derivatives.
Density in L² recovers each row. This avoids any simultaneous choice
of null sets indexed by the smooth sections.
-/

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

namespace Curvature.Heat.Plane.BundleData

open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)

private theorem eq_of_components {f g : X → B.ModelC} (hf : MemLp f 2 P.μ)
    (hg : MemLp g 2 P.μ)
    (h : ∀ s : B.tests, (fun x => ⟪B.coords.encode s.val x,f x⟫_ℂ) =ᵐ[P.μ]
      fun x => ⟪B.coords.encode s.val x,g x⟫_ℂ) : f =ᵐ[P.μ] g := by
  apply (hf.toLp_eq_toLp_iff hg).mp
  apply (B.test_dense P 2 (by simp)).eq_of_inner_right ℂ
  intro s
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.testClassLp_ae P 2 s,hf.coeFn_toLp,hg.coeFn_toLp,h s] with x hs hx hy he
  rw [hs,hx,hy]
  exact he

variable {F F' : B.H P} {G G' : B.G P} {φ : X → ℝ}

private theorem row_product_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (F : Lp E 2 P.μ) (G : Lp (Rows E) 2 P.μ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (i : Fin 2) :
    MemLp (P.row (P.weightedGradient φ F G) i) 2 P.μ := by
  have hc : MemLp (fun x => (φ x : ℂ)) ⊤ P.μ :=
    (Complex.continuous_ofReal.comp hφ.continuous).memLp_top_of_hasCompactSupport
      (hk.comp_left Complex.ofReal_zero) _
  have hd : MemLp (fun x => (fderiv ℝ φ x (axis i) : ℂ)) ⊤ P.μ :=
    (Complex.continuous_ofReal.comp
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_top_of_hasCompactSupport
      ((hk.fderiv_apply ℝ (axis i)).comp_left Complex.ofReal_zero) _
  rw [funext (P.row_weightedGradient φ F G i)]
  exact ((P.row_memLp (Lp.memLp G) i).smul (r := 2) hc).add ((Lp.memLp F).smul (r := 2) hd)

/-- The two weak identities need only be assumed separately at the
original and weighted section. -/
theorem weak_product (h : B.Weak P F G) (h' : B.Weak P F' G')
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hF : ⇑F' =ᵐ[P.μ] fun x => (φ x : ℂ) • F x) :
    ⇑G' =ᵐ[P.μ] P.weightedGradient φ F G := by
  have hr (i : Fin 2) : P.row G' i =ᵐ[P.μ] P.row (P.weightedGradient φ F G) i := by
    refine B.eq_of_components P (P.row_memLp (Lp.memLp G') i)
      (row_product_mem P F G hφ hk i) (fun s => ?_)
    have hv := P.ae_iff.mp hF
    have he : (fun x => ⟪B.coords.encode s.val x,F' x⟫_ℂ) =ᵐ[volume]
        fun x => φ x • ⟪B.coords.encode s.val x,F x⟫_ℂ := by
      filter_upwards [hv] with x hx
      rw [hx,inner_smul_right,Complex.real_smul]
    have hh := (B.component_weak P h' s i).eq_of_source
      ((B.component_weak P h s i).mul_cutoff hφ.contDiffOn) (ae_restrict_of_ae he)
    rw [Opens.coe_top,Measure.restrict_univ] at hh
    apply P.ae_iff.mpr
    filter_upwards [hh,hv] with x hhx hx
    simp only [hx,inner_smul_right,Complex.real_smul,mul_add] at hhx
    rw [P.row_weightedGradient,inner_add_right,inner_smul_right,inner_smul_right]
    exact add_right_cancel (hhx.trans (add_right_comm _ _ _))
  filter_upwards [ae_all_iff.mpr hr] with x hx
  exact (P.orthogonal x B.ModelC).symm.injective (funext hx)

end Curvature.Heat.Plane.BundleData
