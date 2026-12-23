import Curvature.Optical.Bootstrap.Fourier
import Curvature.Optical.Massive.Sobolev.Levels
import Curvature.Optical.ShortNull.Trace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Traces of finite lists on the sections of a leaf chart

The fixed-time part of Lemma `st:fd115-3:connections`. The trace estimate holds for each entry of a
list. The Euclidean square sum of the entries bounds the half norm of the restricted list, and this
norm bounds the norm in `L²(dy)`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff FourierTransform Manifold Topology
noncomputable section

namespace Curvature.Optical.Alignment

open Angular (Space)
open CoordinateDensity (differentialLength)
open Heat.Plane (X)
open Optical.ShortNull (LeafChart flatHalf flatHalf_of_memLp complexify)
open Sharp.Euclidean (component component_ae realSize realSize_sq)
open Sobolev (L2Class)

variable {ι : Type*} [Fintype ι]

/-- The entries of a list on the plane with finite half norms bound the half norm of the list. -/
theorem list_half {F : X → EuclideanSpace ℝ ι} {M : ℝ≥0∞} (hF : MemLp F 2 volume)
    (h : ∀ i, flatHalf (fun y => F y i) ≤ M) :
    realSize (1/2) (hF.toLp F) ≤ ENNReal.ofReal (√(Fintype.card ι)) * M := by
  classical
  have he (i : ι) : Sharp.hSize (1/2) (𝓕 (component (EuclideanSpace.basisFun ι ℝ) i
      (hF.toLp F)) : L2Class 2 ℂ) = flatHalf fun y => F y i := by
    have hae : (component (EuclideanSpace.basisFun ι ℝ) i (hF.toLp F) : X → ℂ) =ᵐ[volume]
        complexify fun y => F y i := by
      filter_upwards [component_ae (EuclideanSpace.basisFun ι ℝ) i (hF.toLp F),hF.coeFn_toLp]
        with y h₁ h₂
      rw [h₁,h₂]
      simp [complexify]
    have hm : MemLp (complexify fun y => F y i) 2 volume :=
      (Lp.memLp _).ae_eq hae
    rw [flatHalf_of_memLp hm]
    refine congrArg (fun u : L2Class 2 ℂ => Sharp.hSize (1/2) (𝓕 u : L2Class 2 ℂ)) ?_
    exact Lp.ext (hae.trans hm.coeFn_toLp.symm)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [realSize_sq (EuclideanSpace.basisFun ι ℝ),mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine (Finset.sum_le_sum fun i _ => ENNReal.pow_le_pow_left ((he i).trans_le (h i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- The half norm dominates the norm in `L²(dy)`. -/
theorem enorm_le_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : L2Class 2 E) : ‖u‖ₑ ≤ realSize (1/2) u := by
  rw [← Massive.Sums.real_zero u]
  refine eLpNorm_mono fun ξ => ?_
  rw [norm_smul,norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hw := Sobolev.one_le_weight ξ
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hw (by norm_num)

/-- The factor of the trace of a list with index type `ι` in a leaf chart of constant C. -/
def traceCost (ι : Type*) [Fintype ι] (C : ℝ) : ℝ :=
  √(Fintype.card ι) * (2^(-(1/2:ℝ)) * C ^ (5/4:ℝ))

/-- The trace of a list of smooth functions on a section, for bounds of the list in `L²(Σ)` and of
the differentials of its entries. -/
theorem list_trace {g : BilinearField (𝓡 3) Space} {w : Space → ℝ} {C : ℝ}
    (Φ : LeafChart (𝓡 3) g w C) {U : ι → Space → ℝ} (hU : ∀ i, ContDiff ℝ ∞ (U i))
    {A₀ A₁ : ℝ≥0∞}
    (h₀ : eLpNorm (fun x => √(∑ i, U i x ^ 2)) 2
      (Φ.riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) ≤ A₀)
    (h₁ : ∀ i, eLpNorm (differentialLength g (U i)) 2
      (Φ.riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) ≤ A₁)
    (hA : A₀ + A₁ < ⊤) (c : ℝ) :
    ∃ hF : MemLp (fun y : X => WithLp.toLp 2 fun i => U i (Φ.map (c,y))) 2 volume,
      realSize (1/2) (hF.toLp _) ≤ ENNReal.ofReal (traceCost ι C) * (A₀ + A₁) ∧
      eLpNorm (fun y : X => WithLp.toLp 2 fun i => U i (Φ.map (c,y))) 2 volume ≤
        ENNReal.ofReal (traceCost ι C) * (A₀ + A₁) := by
  have hs (i : ι) : Φ.size (EuclideanSpace.basisFun (Fin 3) ℝ) (U i) ≤ A₀ + A₁ := by
    refine add_le_add (le_trans (eLpNorm_mono fun x => ?_) h₀) (h₁ i)
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => U j x ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hf (i : ι) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) 1 (U i) :=
    ((hU i).of_le (by simp)).contMDiff
  have ht (i : ι) := Φ.trace_bounds (EuclideanSpace.basisFun (Fin 3) ℝ) (hf i) c
  have hm (i : ι) : MemLp (fun y : X => U i (Φ.map (c,y))) 2 volume := by
    refine ⟨((hU i).continuous.comp (Φ.map.continuous.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable,?_⟩
    have h := (Φ.trace_mem (EuclideanSpace.basisFun (Fin 3) ℝ) (hf i)
      ((le_self_add.trans (hs i)).trans_lt hA) ((le_add_self.trans (hs i)).trans_lt hA) c).2.2.2
    by_contra hn
    refine h.ne (dif_neg fun hc => hn ?_)
    rw [← ShortNull.eLpNorm_complexify (fun y : X => U i (Φ.map (c,y))) 2]
    exact hc.2
  have hF : MemLp (fun y : X => WithLp.toLp 2 fun i => U i (Φ.map (c,y))) 2 volume :=
    memLp_piLp_iff.mpr hm
  have hC : ENNReal.ofReal (traceCost ι C) * (A₀ + A₁) = ENNReal.ofReal (√(Fintype.card ι)) *
      (ENNReal.ofReal (2^(-(1/2:ℝ)) * C ^ (5/4:ℝ)) * (A₀ + A₁)) := by
    rw [traceCost,ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc]
  have hb : realSize (1/2) (hF.toLp _) ≤ ENNReal.ofReal (traceCost ι C) * (A₀ + A₁) := by
    rw [hC]
    exact list_half hF fun i => (ht i).2.2.1.trans (mul_le_mul_right (hs i) _)
  refine ⟨hF,hb,?_⟩
  rw [← Lp.enorm_toLp (hf := hF)]
  exact (enorm_le_half _).trans hb

end Curvature.Optical.Alignment
