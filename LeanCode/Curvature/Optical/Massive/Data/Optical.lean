import Curvature.Optical.Massive.Data.Blocks
import Curvature.Optical.Massive.Setting
import Curvature.Optical.Hodge.Analysis.Besov

/-!
# Geometric norms on an actual face

On a small optical face the full real heat list is the first
component of the Hodge heat output. The imaginary component is
zero. This gives exactly the prescribed P⁰ and B⁰ norms, including
the use of a Borel representative only in the bulk.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive.Face

open Sharp (X)
open Sharp.Frame (ListSpace)
open Heat (Profiles)
open Heat.Parameter (Time completed Lists)
open Hodge (Comparison Components intervalMeasure)
open Fourier.ProductL2 (slice_zero coe_slice)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η s : ℝ} (D : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def comparison : Comparison D.toSetting where
  K _ := 4*C₀
  one _ := by linarith only [D.one]
  bounds t := ((D.family hc).slice t).bounds_sharp

variable (p : Profiles) {r : ℕ} (f : Time s × X → ListSpace r)
local notation "F" => D.family hc
local notation "A" => D.comparison hc

theorem leaf_eq (t : Time s) : (A).leaf t = ((F).slice t).unboundedLeaf := rfl

theorem read_eq (t : Time s) (v : Lp (ListSpace r) 2 ((A).leaf t).P.μ) :
    (A).read t v = WithLp.toLp 2 (((A).leaf t).read r v,0) := by
  let R := Components.part r (RCLike.reCLM : ℝ →L[ℝ] ℝ)
  let I := Components.part r (RCLike.imCLM : ℝ →L[ℝ] ℝ)
  have he : R.compLpL 2 _ v = v := by
    apply Lp.ext
    filter_upwards [R.coeFn_compLpL v] with y hy
    rw [hy]
    rfl
  have hi : I.compLpL 2 _ v = 0 := by
    apply Lp.ext
    filter_upwards [I.coeFn_compLpL v,Lp.coeFn_zero (ListSpace r) 2 ((A).leaf t).P.μ] with y hy hz
    rw [hy,hz]
    rfl
  change WithLp.toLp 2 (((A).leaf t).read r (R.compLpL 2 _ v),
    ((A).leaf t).read r (I.compLpL 2 _ v)) = _
  rw [he,hi,map_zero]

theorem sample_eq (t : Time s) :
    (A).sample t f = WithLp.toLp 2 (Fourier.ProductL2.slice volume f t,0) := by
  rw [Comparison.sample,D.read_eq]
  let L := (A).leaf t
  have he : L.read r (Fourier.ProductL2.slice L.P.μ f t) = Fourier.ProductL2.slice volume f t := by
    by_cases hm : MemLp (fun x => f (t,x)) 2 volume
    · exact Lp.ext ((L.read_ae r _).trans (EventuallyEq.trans (L.P.ae_iff.mp
        (coe_slice (L.P.memLp_iff.mpr hm))) (coe_slice hm).symm))
    rw [slice_zero (mt L.P.memLp_iff.mp hm),map_zero,slice_zero hm]
  rw [he]

theorem output_eq (j : ℕ) (t : Time s) :
    (A).output p f j t = WithLp.toLp 2
      ((F).block p (Fourier.ProductL2.slice volume f) j t,0) := by
  rw [Comparison.output,D.sample_eq]
  simp only [Comparison.block,map_zero,(F).block_eq]
  rfl

theorem output_area (j : ℕ) (t : Time s) :
    (A).areaNorm t ((A).output p f j t) =
      ‖(F).areaBlock p (Fourier.ProductL2.slice volume f) j t‖ₑ := by
  rw [D.output_eq,Comparison.areaNorm]
  simp only [map_zero,← ofReal_norm,WithLp.norm_toLp_fst]
  change ENNReal.ofReal ‖(((F).leaf t).read r).symm
    (((F).leaf t).read r ((F).areaBlock p (Fourier.ProductL2.slice volume f) j t))‖ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable {f} {q : Mode} {u : Time s → Lists r}

theorem output_measurable (hu : Admissible q f u) (j : ℕ) :
    StronglyMeasurable[completed s] ((A).output p f j) := by
  rw [funext (D.output_eq hc p f j)]
  exact (WithLp.prod_continuous_toLp 2 _ _).comp_stronglyMeasurable
    (((F).block_measurable p hu.canonical j).1.prodMk stronglyMeasurable_const)

theorem P0_eq (hu : Admissible .two f u) (hb : StronglyMeasurable f) :
    (F).Y p .two f = (A).P0 p f := by
  have hh : (A).Mixed p f := by
    refine ⟨hb,?_,D.output_measurable hc p hu⟩
    have hg := hu.required
    unfold Required at hg
    refine Filter.Eventually.mono hg fun t ht => ?_
    ·
      rw [Comparison.admissible,← (A).measure t]
      exact ((A).leaf t).P.memLp_iff.mpr ht
  rw [(F).Y_eq p hu.canonical,(F).Yq_two,Comparison.P0,if_pos hh]
  refine tsum_congr fun j => eLpNorm_congr_enorm_ae (.of_forall fun t => ?_)
  rw [D.output_eq,← ofReal_norm,← ofReal_norm,WithLp.norm_toLp_fst]

theorem B0_eq (hu : Admissible .sup f u) :
    (F).Y p .sup f = (A).B0 p f := by
  have hh : (A).AllTimes p f := by
    refine ⟨hu.joint,?_,D.output_measurable hc p hu⟩
    refine fun t => ?_
    have ht := hu.required t
    ·
      rw [Comparison.admissible,← (A).measure t]
      exact ((A).leaf t).P.memLp_iff.mpr ht
  rw [(F).Y_eq p hu.canonical,(F).Yq_sup,Comparison.B0,if_pos hh]
  simp only [D.output_area]

end Curvature.Optical.Massive.Face
