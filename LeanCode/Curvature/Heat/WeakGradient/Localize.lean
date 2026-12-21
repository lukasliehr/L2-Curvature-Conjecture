import Curvature.Heat.Plane.Energy
import Curvature.Heat.PlaneDensity.Sections

/-!
# Reconstructing a compact truncation from scalar coefficients

In `st:heat-a:form-domain`(5) a finite partition and cutoff local
orthonormal frames expand a truncated section as a finite sum. Each
summand has one scalar component and one compact smooth section.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal InnerProductSpace ContDiff Manifold

noncomputable section

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)

private def InForm (f : X → B.ModelC) : Prop :=
  ∃ u : (B.testGraph P).Domain, ⇑((B.testGraph P).iota u) =ᵐ[P.μ] f

private theorem sum_inForm {κ : Type*} [Fintype κ] {f : κ → X → B.ModelC}
    (h : ∀ i, B.InForm P (f i)) : B.InForm P (fun x => ∑ i, f i x) := by
  unfold InForm at h
  choose u hu using h
  refine ⟨∑ i, u i,?_⟩
  rw [map_sum]
  apply (Lp.coeFn_fun_finsetSum Finset.univ _).trans
  filter_upwards [ae_all_iff.mpr hu] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

/-- Only use local orthonormality on the supports of the pieces.
No restriction is imposed on the Borel representative of `F`. -/
theorem localize (F : B.H P)
    (h : ∀ t s : B.tests, ∃ u : (B.testGraph P).Domain,
      ⇑((B.testGraph P).iota u) =ᵐ[P.μ] fun x =>
        ⟪B.coords.encode t.val x,F x⟫_ℂ • B.coords.encode s.val x)
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ u : (B.testGraph P).Domain, ⇑((B.testGraph P).iota u) =ᵐ[P.μ]
      fun x => (χ x : ℂ) • F x := by
  choose U ho ha t _ hb using B.exists_encoded_frame
  obtain ⟨n,j,ρ,_,_,hρ,_,W,_,hW,he⟩ :=
    finite_smooth_partition 𝓘(ℝ,X) (show IsCompact (tsupport χ) from hk) U ho
      (fun x _ => mem_iUnion.mpr ⟨x,ha x⟩)
  let α (k : Fin n) (x : X) := χ x * ρ k x
  have hk (k : Fin n) : B.InForm P (fun x => (α k x : ℂ) • F x) := by
    let s := t (j k)
    let coeff (i : Fin (finrank ℝ B.A)) (x : X) := ⟪B.coords.encode (s i).val x,F x⟫_ℂ
    have hex : (fun x => (α k x : ℂ) • F x) =
        fun x => ∑ i, (α k x : ℂ) • (coeff i x • B.coords.encode (s i).val x) := by
      funext x
      by_cases hx : x ∈ U (j k)
      · obtain ⟨b,hb'⟩ := hb (j k) x hx
        simp only [coeff,s,← hb',← Finset.smul_sum,b.sum_repr']
      · have hz : ρ k x = 0 := image_eq_zero_of_notMem_tsupport (mt (@(hρ k).2 x) hx)
        simp [α,hz]
    rw [hex]
    apply B.sum_inForm P (f := fun i x =>
      (α k x : ℂ) • (coeff i x • B.coords.encode (s i).val x))
    intro i
    have hc : ContDiff ℝ ∞ (α k) := hχ.mul (ρ k).contMDiff.contDiff
    let v : B.tests := ⟨_,B.test_weight hc (s i).property⟩
    obtain ⟨u,hu⟩ := h (s i) v
    refine ⟨u,hu.trans (.of_eq ?_)⟩
    funext x
    have hv : B.coords.encode v.val x = (α k x : ℂ) • B.coords.encode (s i).val x :=
      map_smul (B.iso x) _ _
    rw [hv,smul_comm]
  obtain ⟨u,hu⟩ := B.sum_inForm P (f := fun k x => (α k x : ℂ) • F x) hk
  refine ⟨u,hu.trans (.of_eq ?_)⟩
  funext x
  rw [← Finset.sum_smul,← Complex.ofReal_sum]
  by_cases hx : x ∈ tsupport χ
  · simp only [α,← Finset.mul_sum,he x (hW hx),mul_one]
  · simp [α,image_eq_zero_of_notMem_tsupport hx]

end Curvature.Heat.Plane.BundleData
