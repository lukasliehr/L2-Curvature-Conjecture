import Curvature.Optical.Alignment.ListTrace
import Curvature.Optical.ScreenRules.FrameEquation
import Curvature.Optical.ShortNull.Sobolev.Differential

/-!
# Traces of frame arrays and of localized arrays

The fixed-time estimates in the proof of Lemma `st:fd115-3:connections`. The metric length of a
differential is the square sum of the derivatives along an orthonormal frame. An array in `L⁴(Σ)`
with derivative in `L²(Σ)` is multiplied by a cutoff with bounded metric gradient and support of
finite volume. Hölder's inequality on the support gives the bounds in `L²(Σ)`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Alignment

open Angular (Space)
open CoordinateDensity (differentialLength)
open Optical.ShortNull (LeafChart)
open Sharp.Euclidean (realSize)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} [Fintype ι]

/-- The Euclidean length of a list of functions. -/
def listLength (U : ι → Space → ℝ) (x : Space) : ℝ := √(∑ i, U i x ^ 2)

/-- The derivatives of a list along a frame, with the derivative index first. -/
def frameD (E : Fin 3 → Space → Space) (U : ι → Space → ℝ) (I : Fin 3 × ι) (x : Space) : ℝ :=
  fderiv ℝ (U I.2) x (E I.1 x)

theorem listLength_nonneg (U : ι → Space → ℝ) (x : Space) : 0 ≤ listLength U x :=
  Real.sqrt_nonneg _

theorem entry_le (U : ι → Space → ℝ) (i : ι) (x : Space) : |U i x| ≤ listLength U x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => U j x ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

section Frame
variable {g : BilinearField (𝓡 3) Space} (hg : IsRiemannian (𝓡 3) g) {E : Fin 3 → Space → Space}
    (ho : ∀ x i l, CoordinateDensity.form (d := 3) g x (E i x) (E l x) = if i = l then 1 else 0)
include hg ho

theorem length_frame (f : Space → ℝ) (x : Space) :
    differentialLength g f x = √(∑ m, fderiv ℝ f x (E m x) ^ 2) := by
  have hl : LinearIndependent ℝ fun i => E i x := by
    refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
    have h := congrArg (fun w => CoordinateDensity.form (d := 3) g x w (E l x)) hc
    simpa [map_sum,ho] using h
  let b : Basis (Fin 3) ℝ Space := basisOfLinearIndependentOfCardEqFinrank hl (by simp)
  have hb (i : Fin 3) : b i = E i x := by simp [b]
  have hf : Observer.OrthoFrame (g x).toBilinForm (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) :=
    fun i j => by
      change CoordinateDensity.form (d := 3) g x (b i) (b j) = _
      rw [hb,hb]
      exact ho x i j
  refine (CoordinateDensity.differentialLength_frame hg hf f).trans ?_
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun m _ => ?_)
  rw [Real.norm_eq_abs,sq_abs]
  exact congrArg (fun a : ℝ => a ^ 2) ((congrArg (fun L : Space →L[ℝ] ℝ => L (b m))
    (mfderiv_eq_fderiv (f := f) (x := x))).trans (congrArg _ (hb m)))

theorem length_entry (U : ι → Space → ℝ) (i : ι) (x : Space) :
    differentialLength g (U i) x ≤ listLength (frameD E U) x := by
  rw [length_frame hg ho]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun m _ => Finset.single_le_sum
    (f := fun j => frameD E U (m,j) x ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

end Frame

section Trace
variable {g : BilinearField (𝓡 3) Space} {w : Space → ℝ} {C : ℝ} (Φ : LeafChart (𝓡 3) g w C)
    {E : Fin 3 → Space → Space}
    (ho : ∀ x i l, CoordinateDensity.form (d := 3) g x (E i x) (E l x) = if i = l then 1 else 0)
    {U : ι → Space → ℝ} (hU : ∀ i, ContDiff ℝ ∞ (U i))
include ho hU

local notation "μΦ" => Φ.riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- The trace of an array with the bounds of its frame components in `H¹(Σ)`. -/
theorem frame_trace {A₀ A₁ : ℝ≥0∞} (h₀ : eLpNorm (listLength U) 2 μΦ ≤ A₀)
    (h₁ : eLpNorm (listLength (frameD E U)) 2 μΦ ≤ A₁) (hA : A₀ + A₁ < ⊤) (c : ℝ) :
    ∃ hF : MemLp (fun y : R₂ => WithLp.toLp 2 fun i => U i (Φ.map (c,y))) 2 volume,
      realSize (1/2) (hF.toLp _) ≤ ENNReal.ofReal (traceCost ι C) * (A₀ + A₁) ∧
      eLpNorm (fun y : R₂ => WithLp.toLp 2 fun i => U i (Φ.map (c,y))) 2 volume ≤
        ENNReal.ofReal (traceCost ι C) * (A₀ + A₁) := by
  refine list_trace Φ hU h₀ (fun i => le_trans (eLpNorm_mono_real fun x => ?_) h₁) hA c
  rw [Real.norm_of_nonneg (CoordinateDensity.differentialLength_nonneg _ _ _)]
  exact length_entry Φ.riemannian ho U i x

/-- The trace of an array in `L⁴(Σ)` with derivative in `L²(Σ)` after multiplication by a cutoff. -/
theorem cut_trace {ϑ : Space → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hr : ∀ x, ϑ x ∈ Icc (0:ℝ) 1) {G : ℝ}
    (hG : ∀ x, differentialLength g ϑ x ≤ G) {V A₀ A₁ : ℝ≥0∞} (hV : μΦ (tsupport ϑ) ≤ V)
    (h₀ : eLpNorm (listLength U) 4 μΦ ≤ A₀) (h₁ : eLpNorm (listLength (frameD E U)) 2 μΦ ≤ A₁)
    (hA : V ^ (1/4:ℝ) * A₀ + (A₁ + ENNReal.ofReal G * (V ^ (1/4:ℝ) * A₀)) < ⊤) (c : ℝ) :
    ∃ hF : MemLp (fun y : R₂ => WithLp.toLp 2 fun i =>
        ϑ (Φ.map (c,y)) * U i (Φ.map (c,y))) 2 volume,
      realSize (1/2) (hF.toLp _) ≤ ENNReal.ofReal (traceCost ι C) *
        (V ^ (1/4:ℝ) * A₀ + (A₁ + ENNReal.ofReal G * (V ^ (1/4:ℝ) * A₀))) ∧
      eLpNorm (fun y : R₂ => WithLp.toLp 2 fun i => ϑ (Φ.map (c,y)) * U i (Φ.map (c,y))) 2
        volume ≤ ENNReal.ofReal (traceCost ι C) *
          (V ^ (1/4:ℝ) * A₀ + (A₁ + ENNReal.ofReal G * (V ^ (1/4:ℝ) * A₀))) := by
  have hc : Continuous (listLength U) :=
    (continuous_finsetSum _ fun i _ => (hU i).continuous.pow 2).sqrt
  let f := (tsupport ϑ).indicator (listLength U)
  have hf : eLpNorm f 2 μΦ ≤ V ^ (1/4:ℝ) * A₀ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport ϑ).measurableSet]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 4) (by norm_num)
      hc.aestronglyMeasurable).trans ?_
    rw [Measure.restrict_apply_univ,mul_comm]
    have he : (1 / (2:ℝ≥0∞).toReal - 1 / (4:ℝ≥0∞).toReal) = (1/4:ℝ) := by norm_num
    rw [he]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hV (by norm_num))
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h₀)
  have hfm : AEStronglyMeasurable f μΦ :=
    hc.aestronglyMeasurable.indicator (isClosed_tsupport ϑ).measurableSet
  have hf₀ (x : Space) : 0 ≤ f x := indicator_nonneg (fun x _ => listLength_nonneg U x) x
  have hG₀ : 0 ≤ G := (CoordinateDensity.differentialLength_nonneg _ _ _).trans (hG 0)
  refine list_trace Φ (fun i => hϑ.mul (hU i)) ((eLpNorm_mono_real fun x => ?_).trans hf)
    (fun i => ?_) hA c
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hx : x ∈ tsupport ϑ
    · simp only [f,indicator_of_mem hx]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hr x).1 (hr x).2)
    · simp [f,hx,image_eq_zero_of_notMem_tsupport hx]
  · have hd (x : Space) : differentialLength g (fun x => ϑ x * U i x) x ≤
        differentialLength g (U i) x + G * f x := by
      have h₂ := length_frame Φ.riemannian ho (fun x => ϑ x * U i x) x
      have h₃ (m : Fin 3) : fderiv ℝ (fun x => ϑ x * U i x) x (E m x) =
          ϑ x * fderiv ℝ (U i) x (E m x) + U i x * fderiv ℝ ϑ x (E m x) := by
        rw [fderiv_fun_mul (hϑ.differentiable (by simp) x) ((hU i).differentiable (by simp) x)]
        rfl
      let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun m => fderiv ℝ (U i) x (E m x)
      let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun m => fderiv ℝ ϑ x (E m x)
      have h₄ : differentialLength g (fun x => ϑ x * U i x) x = ‖ϑ x • a + U i x • b‖ := by
        rw [h₂,EuclideanSpace.norm_eq]
        refine congrArg Real.sqrt (Finset.sum_congr rfl fun m _ => ?_)
        rw [h₃,Real.norm_eq_abs,sq_abs]
        rfl
      have ha : ‖a‖ = differentialLength g (U i) x := by
        rw [length_frame Φ.riemannian ho,EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs,sq_abs,a]
      have hb : ‖b‖ = differentialLength g ϑ x := by
        rw [length_frame Φ.riemannian ho,EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs,sq_abs,b]
      rw [h₄]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_of_nonneg (hr x).1,ha]
        exact mul_le_of_le_one_left (CoordinateDensity.differentialLength_nonneg _ _ _) (hr x).2
      · rw [norm_smul,Real.norm_eq_abs,hb,mul_comm]
        by_cases hx : x ∈ tsupport ϑ
        · simp only [f,indicator_of_mem hx]
          exact mul_le_mul (hG x) (entry_le U i x) (abs_nonneg _) hG₀
        · have h₅ : differentialLength g ϑ x = 0 := by
            have h₆ : fderiv ℝ ϑ x = 0 := by
              by_contra hn
              exact hx (support_fderiv_subset ℝ hn)
            rw [length_frame Φ.riemannian ho,h₆]
            simp
          rw [h₅,zero_mul]
          exact mul_nonneg hG₀ (hf₀ x)
    have hm : AEStronglyMeasurable (differentialLength g (U i)) μΦ :=
      (CoordinateDensity.differentialLength_continuous Φ.riemannian Φ.cartesian
        ((hU i).of_le (by simp)).contMDiff).aestronglyMeasurable
    refine (eLpNorm_mono_real (g := fun x => differentialLength g (U i) x + G * f x)
      fun x => ?_).trans ?_
    · rw [Real.norm_of_nonneg (CoordinateDensity.differentialLength_nonneg _ _ _)]
      exact hd x
    · refine (eLpNorm_add_le hm (hfm.const_mul G) (by norm_num)).trans (add_le_add ?_ ?_)
      · refine le_trans (eLpNorm_mono_real fun x => ?_) h₁
        rw [Real.norm_of_nonneg (CoordinateDensity.differentialLength_nonneg _ _ _)]
        exact length_entry Φ.riemannian ho U i x
      · refine (eLpNorm_const_smul_le (c := G) (f := f)).trans ?_
        rw [Real.enorm_of_nonneg hG₀]
        exact mul_le_mul_right hf _

end Trace
end Curvature.Optical.Alignment
