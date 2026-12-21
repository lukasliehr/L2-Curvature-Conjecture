import Curvature.Fourier.ProductL2.Slice
import Curvature.Fourier.ProductL2.Joint

/-!
# The product L² isometry

Part 1, `st:fourier:product-L2`. A class is identified by its sections
on an outer full-measure set. The joint representative construction
gives surjectivity directly, including zero and infinite outer measures.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Fourier.ProductL2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [SeparableSpace E] {μ : Measure X} {ν : Measure Y}
    [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)]

theorem mem_slice {f : X × Y → E} (hf : StronglyMeasurable f) (hm : MemLp f 2 (μ.prod ν)) :
    MemLp (slice ν f) 2 μ ∧ eLpNorm (slice ν f) 2 μ = eLpNorm f 2 (μ.prod ν) := by
  have he := norm_eq (μ := μ) (F := slice ν f) hf
    ((slice_mem hf hm).mono fun _ h => (coe_slice h).symm)
  exact ⟨⟨(stronglyMeasurable_slice ν hf).aestronglyMeasurable, he.symm.trans_lt hm.2⟩, he.symm⟩

def toSlices (u : Lp E 2 (μ.prod ν)) : Lp (Lp E 2 ν) 2 μ :=
  (mem_slice (Lp.stronglyMeasurable u) (Lp.memLp u)).1.toLp _

theorem toSlices_apply (u : Lp E 2 (μ.prod ν)) :
    ⇑(toSlices u) =ᵐ[μ] slice ν u := MemLp.coeFn_toLp _

theorem represents (u : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, (fun y => u (x,y)) =ᵐ[ν] toSlices u x := by
  filter_upwards [toSlices_apply u, slice_mem (Lp.stronglyMeasurable u) (Lp.memLp u)] with x he hx
  rw [he]
  exact (coe_slice hx).symm

theorem eq_iff {u : Lp E 2 (μ.prod ν)} {F : Lp (Lp E 2 ν) 2 μ} :
    toSlices u = F ↔ ∀ᵐ x ∂μ, (fun y => u (x,y)) =ᵐ[ν] F x := by
  constructor
  · rintro rfl
    exact represents u
  intro h
  apply Lp.ext
  filter_upwards [represents u,h] with _ hx hy using Lp.ext (hx.symm.trans hy)

/-- Works with any representative, including one only a.e. strongly measurable. -/
theorem toSlices_toLp {f : X × Y → E} (hf : MemLp f 2 (μ.prod ν)) :
    ⇑(toSlices (hf.toLp f)) =ᵐ[μ] slice ν f := by
  filter_upwards [represents (hf.toLp f), Measure.ae_ae_eq_curry_of_prod hf.coeFn_toLp] with x hx hy
  exact (slice_of_ae (hy.symm.trans hx)).symm

theorem norm_toSlices (u : Lp E 2 (μ.prod ν)) : ‖toSlices u‖ = ‖u‖ := by
  rw [toSlices, Lp.norm_toLp, (mem_slice (Lp.stronglyMeasurable u) (Lp.memLp u)).2, Lp.norm_def]

theorem toSlices_add (u v : Lp E 2 (μ.prod ν)) : toSlices (u + v) = toSlices u + toSlices v := by
  apply eq_iff.mpr
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add u v), represents u,
    represents v,Lp.coeFn_add (toSlices u) (toSlices v)] with x he hu hv hx
  rw [hx,Pi.add_apply]
  exact he.trans ((hu.add hv).trans (Lp.coeFn_add _ _).symm)

theorem surjective [CompleteSpace E] :
    Function.Surjective (toSlices (E := E) (μ := μ) (ν := ν)) := by
  intro F
  obtain ⟨f,hf,he⟩ := joint (Lp.stronglyMeasurable F)
  have hm : MemLp f 2 (μ.prod ν) :=
    ⟨hf.aestronglyMeasurable, (norm_eq hf (.of_forall he)).trans_lt (Lp.memLp F).2⟩
  refine ⟨hm.toLp f,eq_iff.mpr ?_⟩
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hm.coeFn_toLp] with x hx using hx.trans (he x)

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

theorem toSlices_smul (c : 𝕜) (u : Lp E 2 (μ.prod ν)) :
    toSlices (c • u) = c • toSlices u := by
  apply eq_iff.mpr
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul c u), represents u,
    Lp.coeFn_smul c (toSlices u)] with x he hu hx
  rw [hx,Pi.smul_apply]
  filter_upwards [he,hu,Lp.coeFn_smul c (toSlices u x)] with y hy hu' hx'
  simp only [Function.curry] at hy
  rw [hy, hx', Pi.smul_apply, Pi.smul_apply, hu']

def isometry (μ : Measure X) (ν : Measure Y) [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)] :
    Lp E 2 (μ.prod ν) →ₗᵢ[𝕜] Lp (Lp E 2 ν) 2 μ where
  toFun := toSlices
  map_add' := toSlices_add
  map_smul' := toSlices_smul 𝕜
  norm_map' := norm_toSlices

variable [CompleteSpace E]

def equiv (μ : Measure X) (ν : Measure Y) [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)] :
    Lp E 2 (μ.prod ν) ≃ₗᵢ[𝕜] Lp (Lp E 2 ν) 2 μ :=
  LinearIsometryEquiv.ofSurjective (isometry 𝕜 μ ν) surjective

theorem equiv_toLp {f : X × Y → E} (hf : MemLp f 2 (μ.prod ν)) :
    ⇑(equiv 𝕜 μ ν (hf.toLp f)) =ᵐ[μ] slice ν f := toSlices_toLp hf

theorem norm_sq {f : X × Y → E} (hf : MemLp f 2 (μ.prod ν)) :
    ‖equiv 𝕜 μ ν (hf.toLp f)‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ.prod ν := by
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp,
    hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∫ z, ‖f z‖ ^ 2 ∂μ.prod ν) (n := 2) (by positivity) (by decide)

end Curvature.Fourier.ProductL2
