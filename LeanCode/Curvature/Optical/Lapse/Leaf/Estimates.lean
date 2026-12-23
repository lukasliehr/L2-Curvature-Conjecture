import Curvature.Elliptic.ReferenceLapse.TensorSix
import Curvature.Optical.Lapse.Leaf.Lengths
import Curvature.ReferenceLapse.Low.Leaf

/-!
# Uniform leaf inputs from the connection data

Lemma `st:fd109-1:lapse-leaf`. With `D = S₃ Λ^(3/2)` the spatial connection array has all leaf
norms `2 ≤ p ≤ 6` at most `max 1 D η`, and the leaf curvature and the second form are at most
`(4 + 3 D^(3/2)) η` in the norms of the reference lapse estimate.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Green.LogLapse (K dK R)
open Harmonic (X volumeMeasure)
open GlobalChart (sobolevFactor)
open ReferenceLapse (eLpNorm_scale one_le_sobolev tensorH1 tensorH1_bounds)

/-- The constant `M_Λ = 4 + 3 D_Λ^(3/2)` with `D_Λ = S₃ Λ^(3/2)`. -/
def leafFactor (Λ : ℝ) : ℝ := 4 + 3 * sobolevFactor Λ ^ (3/2:ℝ)

theorem leafFactor_ge {Λ : ℝ} (hΛ : 1 ≤ Λ) : 4 ≤ leafFactor Λ := by
  have h : 0 ≤ sobolevFactor Λ ^ (3/2:ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans (one_le_sobolev hΛ)) _
  rw [leafFactor]
  linarith only [h]

/-- The square of a function in L² is its fourth norm squared. -/
theorem eLpNorm_square {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ) (μ : Measure Y) :
    eLpNorm (fun x => f x ^ 2) 2 μ = eLpNorm f 4 μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := 2) (μ := μ) f (q := 2) two_pos
  have h₂ : (2:ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  rw [h₂] at h
  refine Eq.trans ?_ (h.trans (ENNReal.rpow_natCast _ 2))
  congr 1
  funext x
  rw [Real.norm_eq_abs,Real.rpow_two,sq_abs]

/-- A function with `L²` and `L⁶` bounds has every norm in between bounded by both. -/
theorem eLpNorm_between_six {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hf : Measurable f) {p A : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≤ 6) (h₂ : eLpNorm f 2 μ ≤ A)
    (h₆ : eLpNorm f 6 μ ≤ A) : eLpNorm f p μ ≤ A := by
  have h₀ : p ≠ 0 := (zero_lt_two.trans_le hp).ne'
  have ht : p ≠ ⊤ := (hp'.trans_lt (by finiteness)).ne
  have hq : 2 ≤ p.toReal := by simpa using (ENNReal.toReal_le_toReal (by norm_num) ht).mpr hp
  have hq' : p.toReal ≤ 6 := by simpa using (ENNReal.toReal_le_toReal ht (by norm_num)).mpr hp'
  have hq₀ : 0 < p.toReal := zero_lt_two.trans_le hq
  let θ := 3/2 - 3 / p.toReal
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    constructor
    · have h : 3 / p.toReal ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) two_pos hq
      exact sub_nonneg.mpr h
    · have h : 3 / 6 ≤ 3 / p.toReal := div_le_div_of_nonneg_left (by norm_num) hq₀ hq'
      change 3/2 - 3 / p.toReal ≤ 1
      linarith only [h]
  have he : ENNReal.ofReal (1-θ) / 2 + ENNReal.ofReal θ / 6 = p⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (ENNReal.inv_ne_top.mpr h₀)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div,ENNReal.toReal_div,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2),ENNReal.toReal_ofReal hθ.1,ENNReal.toReal_inv]
    simp only [θ,ENNReal.toReal_ofNat]
    ring
  refine (Sequence.interpolation (μ := μ) hf.norm hθ he).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow h₂ (sub_nonneg.mpr hθ.2))
      (ENNReal.rpow_le_rpow h₆ hθ.1)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,ENNReal.rpow_one]

/-- The fourth norm between `L²` and `L⁶`. -/
theorem eLpNorm_four {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hf : Measurable f) {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h₂ : eLpNorm f 2 μ ≤ ENNReal.ofReal a) (h₆ : eLpNorm f 6 μ ≤ ENNReal.ofReal (D*a)) :
    eLpNorm f 4 μ ^ 2 ≤ ENNReal.ofReal (D ^ (3/2:ℝ) * a ^ 2) := by
  have he : ENNReal.ofReal (1-3/4) / 2 + ENNReal.ofReal (3/4) / 6 = (4:ℝ≥0∞)⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div,ENNReal.toReal_div,
      ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_inv]
    norm_num
  have h := (Sequence.interpolation (μ := μ) hf.norm (θ := 3/4) ⟨by norm_num,by norm_num⟩ he).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num)) (ENNReal.rpow_le_rpow h₆ (by norm_num)))
  refine (pow_le_pow_left₀ zero_le h 2).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD ha) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _),← ENNReal.ofReal_pow (mul_nonneg
      (Real.rpow_nonneg ha _) (Real.rpow_nonneg (mul_nonneg hD ha) _))]
  congr 1
  rw [Real.mul_rpow hD ha]
  have h₁ : a ^ (1-3/4:ℝ) * (D ^ (3/4:ℝ) * a ^ (3/4:ℝ)) = D ^ (3/4:ℝ) * a := by
    rw [mul_left_comm,← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),sub_add_cancel,
      Real.rpow_one]
  rw [h₁,mul_pow,← Real.rpow_natCast (D ^ (3/4:ℝ)),← Real.rpow_mul hD]
  norm_num

namespace Framed

local notation "S" => 𝓘(ℝ,X)

variable {s : ℝ} (B : Framed s) {t : ℝ} {ι : Type*} [Fintype ι]
    {U : ι → ChartPoint → ℝ} {p : ℝ≥0∞}

theorem leafNorm_eq (ht : t ∈ Icc 0 s) (U : ι → ChartPoint → ℝ) :
    B.leafNorm t p U = eLpNorm (fun x => len U (t,x)) p (volumeMeasure (B.leaf_riemannian ht)) := by
  rw [leafNorm,B.leaf_volume ht]
  rfl

omit [Fintype ι] in
theorem slice_smooth {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) :
    ContDiff ℝ ∞ fun x : X => f (t,x) :=
  contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ => ⟨ht,mem_univ _⟩)

theorem len_continuous (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (ht : t ∈ Icc 0 s) :
    Continuous fun x : X => len U (t,x) :=
  (continuous_finsetSum _ fun i _ => ((slice_smooth (hU i) ht).continuous.pow 2)).sqrt

/-- A smooth array on one leaf. -/
def arrayAt (U : ι → ChartPoint → ℝ) (t : ℝ) (x : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => U i (t,x)

theorem arrayAt_norm (U : ι → ChartPoint → ℝ) (t : ℝ) (x : X) :
    ‖arrayAt U t x‖ = len U (t,x) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem arrayAt_smooth (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (ht : t ∈ Icc 0 s) :
    ContDiff ℝ ∞ (arrayAt U t) :=
  contDiff_euclidean.mpr fun i => slice_smooth (hU i) ht

/-- The frame derivatives of an array have the length of its differential on a leaf. -/
theorem arrayAt_deriv (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (ht : t ∈ Icc 0 s) (x : X) :
    Elliptic.ReferenceLapse.covectorLength (B.leaf_riemannian ht) (mvfderiv S (arrayAt U t) x) =
      len (B.d U) (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  rw [Elliptic.ReferenceLapse.covectorLength_frame _ (B.frameAt ht x).property]
  have h (i : Fin 3) (a : ι) :
      (mvfderiv S (arrayAt U t) x ((B.frameAt ht x).val i) : EuclideanSpace ℝ ι) a =
        B.d U (i,a) (t,x) := by
    have h₁ := AngularGeometry.NormalSlab.slice_deriv (J := B.times) (E := X) (z := (t,x)) ht
      (((hU a).differentiableOn (by simp)) (t,x) hz)
    have h₂ : HasFDerivAt (arrayAt U t) (fderiv ℝ (arrayAt U t) x) x :=
      ((arrayAt_smooth hU ht).differentiable (by simp) x).hasFDerivAt
    have h₃ := (((EuclideanSpace.proj a : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x h₂).unique h₁)
    have h₄ := DFunLike.congr_fun h₃ ((B.e i.succ (t,x)).2)
    have h₅ : (mvfderiv S (arrayAt U t) x ((B.frameAt ht x).val i) : EuclideanSpace ℝ ι) =
        fderiv ℝ (arrayAt U t) x (B.e i.succ (t,x)).2 := by
      rw [← B.frameAt_apply ht x i]
      exact congrArg (fun L : X →L[ℝ] EuclideanSpace ℝ ι => L ((B.frameAt ht x).val i))
        mfderiv_eq_fderiv
    rw [h₅]
    refine h₄.trans ?_
    change fderivWithin ℝ (U a) (slab s) (t,x) (0,(B.e i.succ (t,x)).2) = _
    rw [← B.e_succ hz i]
    rfl
  rw [len,DivCurl.arrayNorm,Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs,sq_abs,h]

namespace LeafBound
variable {Λ η : ℝ} {B : Framed s} (H : B.LeafBound Λ η t)
include H

theorem connection_two : eLpNorm (fun x => len B.spatial (t,x)) 2
    (volumeMeasure (B.leaf_riemannian H.time)) ≤ ENNReal.ofReal η :=
  (B.leafNorm_eq H.time B.spatial).symm.trans_le H.spatial

/-- The Sobolev bound of the connection array on a leaf. -/
theorem connection_six : eLpNorm (fun x => len B.spatial (t,x)) 6
    (volumeMeasure (B.leaf_riemannian H.time)) ≤ ENNReal.ofReal (sobolevFactor Λ * η) := by
  have h₂ : eLpNorm (arrayAt B.spatial t) 2 (volumeMeasure (B.leaf_riemannian H.time)) < ⊤ := by
    rw [← eLpNorm_norm]
    simp only [arrayAt_norm]
    exact (H.connection_two).trans_lt ENNReal.ofReal_lt_top
  have h := Elliptic.ReferenceLapse.array_six (B.leaf_riemannian H.time) cartesian
    (EuclideanSpace.basisFun (Fin 3) ℝ) H.one (H.chart)
    (contMDiff_iff_contDiff.mpr (arrayAt_smooth B.spatial_smooth H.time)) (.inl h₂)
  simp only [B.arrayAt_deriv B.spatial_smooth H.time] at h
  rw [← eLpNorm_norm] at h
  simp only [arrayAt_norm] at h
  refine h.trans ?_
  rw [sobolevFactor,ENNReal.ofReal_mul (zero_le_one.trans (one_le_sobolev H.one))]
  exact mul_le_mul_right ((B.leafNorm_eq H.time (B.d B.spatial)).symm.trans_le
    H.d_spatial) _

/-- The connection array in `2 ≤ p ≤ 6`. -/
theorem connection_bound (hp : 2 ≤ p) (hp' : p ≤ 6) :
    B.leafNorm t p B.spatial ≤ ENNReal.ofReal (max 1 (sobolevFactor Λ) * η) := by
  have h₀ := H.nonneg
  rw [B.leafNorm_eq H.time]
  refine eLpNorm_between_six (len_continuous B.spatial_smooth H.time).measurable hp hp'
    ((H.connection_two).trans (ENNReal.ofReal_le_ofReal ?_))
    ((H.connection_six).trans (ENNReal.ofReal_le_ofReal ?_))
  · exact le_mul_of_one_le_left h₀ (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) h₀

theorem connection_square : eLpNorm (fun x => len B.spatial (t,x) ^ 2) 2
    (volumeMeasure (B.leaf_riemannian H.time)) ≤
      ENNReal.ofReal (sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2) := by
  rw [eLpNorm_square]
  exact eLpNorm_four (len_continuous B.spatial_smooth H.time).measurable H.nonneg
    (zero_le_one.trans (one_le_sobolev H.one)) (H.connection_two) (H.connection_six)

private theorem square_le (h₁ : η ≤ 1) : sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2 ≤ sobolevFactor Λ ^ (3/2:ℝ) * η :=
  mul_le_mul_of_nonneg_left (pow_le_of_le_one H.nonneg h₁ two_ne_zero)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_sobolev H.one)) _)

private theorem square_nonneg : 0 ≤ sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2 :=
  mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_sobolev H.one)) _) (sq_nonneg _)

private theorem curvature_two : eLpNorm (fun x => len B.R (t,x)) 2
    (volumeMeasure (B.leaf_riemannian H.time)) ≤ ENNReal.ofReal η :=
  (B.leafNorm_eq H.time B.R).symm.trans_le H.curvature

private theorem double_square : eLpNorm (fun x => 2 * len B.spatial (t,x) ^ 2) 2
    (volumeMeasure (B.leaf_riemannian H.time)) ≤
      ENNReal.ofReal (2 * (sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2)) :=
  eLpNorm_scale zero_le_two (fun _ => (abs_mul _ _).trans_le (by rw [abs_two]))
    (H.connection_square)

theorem ricci_two (hv : B.Vacuum) (hm : B.Maximal) : eLpNorm (R (B.leaf_riemannian H.time)) 2 (volumeMeasure (B.leaf_riemannian H.time)) ≤
    ENNReal.ofReal (η + sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2) :=
  ReferenceLapse.eLpNorm_sum_le (len_continuous B.R_smooth H.time).aestronglyMeasurable
    ((len_continuous B.spatial_smooth H.time).pow 2).aestronglyMeasurable one_le_two
    (fun x => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (B.R_le H.time x hv hm)) (H.curvature_two)
    (H.connection_square) H.nonneg H.square_nonneg

theorem second_two : eLpNorm (K (B.leaf_riemannian H.time) (B.leafK t)) 2
    (volumeMeasure (B.leaf_riemannian H.time)) ≤ ENNReal.ofReal η :=
  (eLpNorm_mono fun x => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
    ((B.K_le H.time x).trans (le_abs_self _))).trans (H.connection_two)

theorem second_derivative_two : eLpNorm (dK (B.leaf_riemannian H.time) (B.leafK t)) 2
    (volumeMeasure (B.leaf_riemannian H.time)) ≤
      ENNReal.ofReal (η + 2 * (sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2)) :=
  ReferenceLapse.eLpNorm_sum_le (len_continuous (B.d_smooth B.spatial_smooth) H.time).aestronglyMeasurable
    (((len_continuous B.spatial_smooth H.time).pow 2).const_mul 2).aestronglyMeasurable one_le_two
    (fun x => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (B.dK_le H.time x))
    ((B.leafNorm_eq H.time (B.d B.spatial)).symm.trans_le H.d_spatial)
    (H.double_square) H.nonneg (mul_nonneg zero_le_two H.square_nonneg)

theorem second_h1 : tensorH1 (B.leaf_riemannian H.time) (B.leafK t) ≤
    ENNReal.ofReal (2 * η + 2 * (sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2)) := by
  have hq (a : ℝ≥0∞) : (a ^ 2) ^ (1/2:ℝ) = a := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.rpow_add_le_add_rpow
    (eLpNorm (K (B.leaf_riemannian H.time) (B.leafK t)) 2 (volumeMeasure (B.leaf_riemannian H.time)) ^ 2)
    (eLpNorm (dK (B.leaf_riemannian H.time) (B.leafK t)) 2 (volumeMeasure (B.leaf_riemannian H.time)) ^ 2)
    (p := 1/2) (by norm_num) (by norm_num)
  rw [hq,hq] at h
  refine h.trans ((add_le_add (H.second_two) (H.second_derivative_two)).trans_eq ?_)
  rw [← ENNReal.ofReal_add H.nonneg (add_nonneg H.nonneg (mul_nonneg zero_le_two H.square_nonneg))]
  congr 1
  ring

/-- The curvature of the leaf and the second form. -/
theorem leaf_sum (hv : B.Vacuum) (hm : B.Maximal) (h₁ : η ≤ 1) : B.leafNorm t 2 B.R +
    eLpNorm (R (B.leaf_riemannian H.time)) 2 (volumeMeasure (B.leaf_riemannian H.time)) +
      tensorH1 (B.leaf_riemannian H.time) (B.leafK t) ≤ ENNReal.ofReal (leafFactor Λ * η) := by
  have h₀ := H.nonneg
  have hq := H.square_nonneg
  refine (add_le_add (add_le_add H.curvature (H.ricci_two hv hm))
    (H.second_h1)).trans ?_
  rw [← ENNReal.ofReal_add h₀ (add_nonneg h₀ hq),← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [leafFactor]
  linarith only [H.square_le h₁]

/-- The ordered four-slot norm of the leaf curvature. -/
theorem leaf_riemann (h₁ : η ≤ 1) : eLpNorm (fun x => (B.leaf_riemannian H.time).tensorNorm
    ((B.leaf_riemannian H.time).jetTensor 0 x)) 2 (volumeMeasure (B.leaf_riemannian H.time)) ≤
      ENNReal.ofReal (leafFactor Λ * η) := by
  have h₀ := H.nonneg
  have hq := H.square_nonneg
  refine (ReferenceLapse.eLpNorm_sum_le (len_continuous B.R_smooth H.time).aestronglyMeasurable
    (((len_continuous B.spatial_smooth H.time).pow 2).const_mul 2).aestronglyMeasurable one_le_two
    (fun x => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (B.riemann_le H.time x))
    (H.curvature_two) (H.double_square) h₀ (mul_nonneg zero_le_two hq)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [leafFactor]
  linarith only [H.square_le h₁,h₀,hq]

end LeafBound
end Framed

namespace Data

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {t : ℝ} {p : ℝ≥0∞} (ht : t ∈ Icc 0 s)
include ht

theorem connection_two : eLpNorm (fun x => Framed.len B.spatial (t,x)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal η := (B.leaf_bounds ht).connection_two

/-- **Lemma** `st:fd109-1:lapse-leaf`, the connection array in `2 ≤ p ≤ 6`. -/
theorem connection_bound (hp : 2 ≤ p) (hp' : p ≤ 6) :
    B.leafNorm t p B.spatial ≤ ENNReal.ofReal (max 1 (sobolevFactor Λ) * η) :=
  (B.leaf_bounds ht).connection_bound hp hp'

/-- **Lemma** `st:fd109-1:lapse-leaf`, the curvature of the leaf and the second form. -/
theorem leaf_sum : B.leafNorm t 2 B.R +
    eLpNorm (R (B.leaf_riemannian ht)) 2 (volumeMeasure (B.leaf_riemannian ht)) +
      tensorH1 (B.leaf_riemannian ht) (B.leafK t) ≤ ENNReal.ofReal (leafFactor Λ * η) :=
  (B.leaf_bounds ht).leaf_sum B.vacuum B.maximal B.range.2

/-- **Lemma** `st:fd109-1:lapse-leaf`, the ordered four-slot norm of the leaf curvature. -/
theorem leaf_riemann : eLpNorm (fun x => (B.leaf_riemannian ht).tensorNorm
    ((B.leaf_riemannian ht).jetTensor 0 x)) 2 (volumeMeasure (B.leaf_riemannian ht)) ≤
      ENNReal.ofReal (leafFactor Λ * η) := (B.leaf_bounds ht).leaf_riemann B.range.2

end Data
end Curvature.Optical.Lapse
