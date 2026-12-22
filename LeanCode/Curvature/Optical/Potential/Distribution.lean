import Curvature.Optical.ScreenAlgebra.Table
import Curvature.Sharp.Setting.Basic
import Curvature.Sobolev.ComplexTests
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Separating a weak time derivative in a parallel frame

The entries of −rγ − zε are fixed real linear maps of the two-vector.
This permits ordinary distributional differentiation with arbitrary
compactly supported tests in the open slab. No trace of the potential
or its weak time derivative at a cap is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
noncomputable section

namespace Curvature.Optical.Potential

open Sharp (X slab)
open Sobolev (HasWeakDeriv)
open Bel.Null (Index J)

abbrev Base := ℝ × X

def region (s : ℝ) : Opens Base := ⟨Ioo 0 s ×ˢ univ,isOpen_Ioo.prod isOpen_univ⟩

def component (i j : Index) : X →L[ℝ] ℝ :=
  (-ScreenAlgebra.delta i j) • EuclideanSpace.proj 0 - (J i j) • EuclideanSpace.proj 1

theorem component_apply (i j : Index) (v : X) :
    component i j v = -v 0 * ScreenAlgebra.delta i j - v 1 * J i j := by
  change -ScreenAlgebra.delta i j * v 0 - J i j * v 1 = _
  ring

def primitive (i j : Index) (k χ : Base → ℝ) (W : Base → X) : Base → ℝ :=
  fun z => k z + (1/2) * χ z - (1/2) * component i j (W z)

def remainder (i j : Index) (R : Base → ℝ) (E : Base → X) : Base → ℝ :=
  fun z => R z - (1/2) * component i j (E z)

def time : Base := (1,0)

variable {s : ℝ} {W D E C : Base → X} {k χ R A : Base → ℝ}

/-- The empty list is equality of the distributions associated to the
two locally integrable functions. The test space is on the open slab. -/
structure Data (s : ℝ) (W D E C : Base → X) : Prop where
  source : MemLp W 2 (slab s)
  derivative : MemLp D 2 (slab s)
  error : MemLp E 2 (slab s)
  weak : HasWeakDeriv volume (region s) [time] W D
  equation : HasWeakDeriv volume (region s) [] (D + E) C

theorem time_value {z : Base} {a : ℝ} (hz : z ∈ region s)
    (hk : ContDiffOn ℝ 1 k (region s))
    (ha : HasDerivAt (fun t => k (t,z.2)) a z.1) :
    fderiv ℝ k z time = a := by
  have hd := (hk.differentiableOn one_ne_zero).differentiableAt ((region s).isOpen.mem_nhds hz)
  have he : HasDerivAt (fun t => (t,z.2)) time z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (hd.hasFDerivAt.comp_hasDerivAt z.1 he).unique ha

theorem separate (h : Data s W D E C) (i j : Index)
    (hk : ContDiffOn ℝ 1 k (region s)) (hχ : ContDiffOn ℝ 1 χ (region s))
    (he : ∀ z ∈ region s, A z =
      fderiv ℝ k z time + (1/2) * fderiv ℝ χ z time -
        (1/2) * component i j (C z) + R z) :
    HasWeakDeriv volume (region s) [time] (primitive i j k χ W)
      (fun z => A z - remainder i j R E z) := by
  letI : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h₁ := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) hk time
  have h₂ := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) hχ time
  have h₃ := h.weak.postcomp (component i j)
  refine ((h₁.add (h₂.smul (1/2))).add (h₃.smul (-(1/2)))).congr ?_ ?_
  · filter_upwards with z
    simp only [primitive,Function.comp_apply,smul_eq_mul]
    ring
  · have hc := (Sobolev.weakDeriv_nil_iff.mp h.equation).2
    filter_upwards [hc,ae_restrict_mem (μ := volume) (region s).isOpen.measurableSet] with z hz hz'
    rw [he z hz',← hz,Pi.add_apply,map_add]
    simp only [remainder,Function.comp_apply,smul_eq_mul]
    ring

theorem distribution {i j : Index} (h : HasWeakDeriv volume (region s) [time] (primitive i j k χ W)
    (fun z => A z - remainder i j R E z))
    (hA : LocallyIntegrableOn A (region s) volume) :
    LocallyIntegrableOn (primitive i j k χ W) (region s) volume ∧
    LocallyIntegrableOn (remainder i j R E) (region s) volume ∧
    ∀ φ : 𝓓(region s,ℝ), (∫ z, φ z * A z) =
      -(∫ z, fderiv ℝ φ z time * primitive i j k χ W z) +
        ∫ z, φ z * remainder i j R E z := by
  have hg : LocallyIntegrableOn (remainder i j R E) (region s) volume := by
    have ht : LocallyIntegrableOn (A - remainder i j R E) (region s) volume := h.target
    simpa using hA.sub ht
  refine ⟨h.source,hg,fun φ => ?_⟩
  have ht := h.equation φ
  simp only [smul_sub,List.length_singleton,pow_one,neg_smul,one_smul,
    Sobolev.testD_cons,Sobolev.testD_nil] at ht
  rw [integral_sub (Sobolev.integrable_test_smul hA φ)
    (Sobolev.integrable_test_smul hg φ)] at ht
  exact sub_eq_iff_eq_add.mp ht

end Curvature.Optical.Potential
