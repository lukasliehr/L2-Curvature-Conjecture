import Curvature.Bel.Cuts.Data

/-!
# Transverse intersections of regular faces

For `st:fd021-1:realization`. A measurable subset of one zero face on
which another function vanishes is null for the first face measure if
the second function has a nonzero derivative in a tangent direction.
The second function need only be smooth near that subset.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Cuts
open Sobolev (Domain)

local notation "S" => 𝓘(ℝ,Domain 3)
local notation "A" => 𝓘(ℝ,ChartPoint)

theorem Level.tangent (L : Level 3 ChartPoint) (p : L.Z) :
    LinearMap.range (mfderiv S A (Subtype.val : L.Z → ChartPoint) p).toLinearMap =
      LinearMap.ker (fderiv ℝ L.f p.val).toLinearMap := by
  let j := (Subtype.val : L.Z → ChartPoint)
  let d := fderiv ℝ L.f p.val
  have hd : d ≠ 0 := L.regular p.val p.property.1 p.property.2
  have hw : ∃ v, d v ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  obtain ⟨v,hv⟩ := hw
  have hs : Function.Surjective d.toLinearMap := by
    intro r
    refine ⟨(r / d v) • v, ?_⟩
    change d (_ • _) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  letI := tangent_finite A p.val
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u,rfl⟩
    have hc := (L.smooth.contDiffAt (L.openW.mem_nhds (L.zeros p.property))).differentiableAt
      (by simp)
    have h₀ : L.f ∘ j = fun _ => 0 := funext fun x => x.property.2
    have he := mfderiv_comp p hc.mdifferentiableAt (L.smooth_val.mdifferentiable (by simp) p)
    rw [h₀,mfderiv_const,mfderiv_eq_fderiv] at he
    exact DFunLike.congr_fun he.symm u
  · letI := tangent_finite S p
    have he := d.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,
      show finrank ℝ ChartPoint = 4 by simp [ChartPoint, ChartSpace, Domain, finrank_prod]] at he
    rw [LinearMap.finrank_range_of_inj (L.immersion p),tangent_finrank]
    change finrank ℝ d.toLinearMap.ker ≤ finrank ℝ (Domain 3)
    rw [show finrank ℝ (Domain 3) = 3 by simp [Domain]]
    omega

namespace Data
variable {ι : Type*} [Fintype ι] (d : Data ι)

theorem transverse_function_null (i : ι) (K : Set ChartPoint) (hK : MeasurableSet K)
    {U : Set ChartPoint} {f : ChartPoint → ℝ} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ q ∈ K, q ∈ U ∧ f q = 0)
    (ht : ∀ q ∈ K, ∃ v, fderiv ℝ (d.f i) q v = 0 ∧ fderiv ℝ f q v ≠ 0) :
    d.σ i K = 0 := by
  let L := d.level i
  let j := (Subtype.val : L.Z → ChartPoint)
  have hc : ContMDiffOn S 𝓘(ℝ) ∞ (f ∘ j) (j ⁻¹' U) :=
    (contMDiffOn_iff_contDiffOn.mpr hf).comp L.smooth_val.contMDiffOn (mapsTo_preimage _ _)
  rw [d.sigma_null i hK]
  apply regular_zero L.hasChartDensity (ho.preimage continuous_subtype_val)
    hc (hK.preimage measurable_subtype_coe)
  intro p hp
  obtain ⟨hu,hz'⟩ := hz p.val hp
  refine ⟨hu,hz',?_⟩
  obtain ⟨v,hv,hv'⟩ := ht p.val hp
  have hm : v ∈ LinearMap.range (mfderiv S A j p).toLinearMap := by
    rw [L.tangent]
    exact hv
  obtain ⟨u,hu'⟩ := hm
  have hd := (hf.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have he := mfderiv_comp p hd.mdifferentiableAt (L.smooth_val.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv] at he
  intro h
  apply hv'
  rw [← hu']
  exact (DFunLike.congr_fun he.symm u).trans (DFunLike.congr_fun h u)

theorem transverse_null (i j : ι) (K : Set ChartPoint) (hK : MeasurableSet K)
    (hs : K ⊆ d.Z i ∩ d.Z j)
    (ht : ∀ q ∈ K, ∃ v, fderiv ℝ (d.f i) q v = 0 ∧ fderiv ℝ (d.f j) q v ≠ 0) :
    d.σ i K = 0 :=
  d.transverse_function_null i K hK (d.openW j) (d.smooth j)
    (fun _ h => ⟨d.Z_sub j (hs h).2,(hs h).2.2⟩) ht

end Data
end Cuts
end Curvature.Bel
