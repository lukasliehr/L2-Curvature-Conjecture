import Curvature.Geometry.Optical.Evaluation
import Curvature.Heat.Setting.Metric
import Curvature.Initial.TensorLeaf.Frame
import Curvature.Measure.Divergence
import Curvature.Optical.Estimates.Cutoff
import Curvature.Optical.PlaneEnergy.Compatible
import Curvature.Optical.PlaneEnergy.Hodge.Pointwise
import Curvature.Sharp.Frame.Spatial

/-!
# The Hodge estimate on one comparable plane

For `st:fd109-2:face-hodge`. Integrate the current of a cut-off field over
the whole plane with its own area. The divergence integrates to zero. The
derivative is unchanged on the ball where the cutoff is one, so its square
is bounded there before the radius goes to infinity.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PlaneHodge

open Tensor Tensor.WeightedContractions
open DivCurl.Recovery.Current (vector vector_smooth)
open Heat.Plane (Comparable)
open Sharp (X)
open Sharp.Frame (basis Regular spatialGradient)
open PlaneEnergy (sectionFlat)

variable {K : ℝ} (P : Comparable K) {n : ℕ} {F : X → Tensor X 0 (n+1)} {q : X → ℝ}

local notation "I₀" => 𝓘(ℝ,X)

attribute [local instance] tangentFinite

/-- Smooth components in the fixed basis are smooth in every chart. -/
theorem regular_univ {r : ℕ} {F : X → Tensor X 0 r} (hF : Regular F) :
    RegularOn basis ∞ (E := X) (M := X) (fun x => F x) univ := by
  refine regular_of_values basis isOpen_univ fun W ho _ Y hY => ?_
  apply contMDiffOn_iff_contDiffOn.mpr
  have hv (x : X) : value (F x) (fun i => Y i x) = ∑ J : Fin r → Fin 2,
      components basis 0 r (F x) (Fin.elim0,J) * ∏ i, basis.dualBasis (J i) (Y i x) := by
    conv_lhs => rw [Tensor.expansion basis (F x),Fintype.sum_subsingleton _ Fin.elim0]
    simp only [value,map_sum,map_smul,evaluate_elementary,Finset.univ_eq_empty (α := Fin 0),
      Finset.prod_empty,one_mul,Function.comp_apply,smul_eq_mul]
  refine ContDiffOn.congr (ContDiffOn.sum fun J _ => (hF Fin.elim0 J).contDiffOn.mul
    (contDiffOn_prod fun i _ => ?_)) fun x _ => hv x
  exact (basis.dualBasis (J i)).toContinuousLinearMap.contDiff.comp_contDiffOn
    (contMDiffOn_vectorSpace_iff_contDiffOn.mp (hY i))

/-- The square of the metric length of a smooth field is smooth. -/
theorem square_smooth {r : ℕ} {F : X → Tensor X 0 r} (hF : Regular F) :
    ContDiff ℝ ∞ (fun x => metricNorm (sectionFlat P x) (F x) ^ 2) := by
  have h (x : X) : metricNorm (sectionFlat P x) (F x) ^ 2 =
      ∑ J : Fin r → Fin 2, value (F x) (fun i => Initial.TensorLeaf.e P x (J i)) ^ 2 := by
    rw [norm_sq (sectionFlat P x) (Initial.TensorLeaf.e P x) (Initial.TensorLeaf.ortho P x)]
    refine Finset.sum_congr rfl fun J _ => congrArg (· ^ 2) ?_
    rw [components_eq_evaluate,value]
    exact congrArg (fun u => evaluate u _ (F x)) (Subsingleton.elim _ _)
  rw [funext h]
  refine ContDiff.sum fun J _ => ContDiff.pow ?_ 2
  exact contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp
    (smooth_value (X := fun i x => Initial.TensorLeaf.e P x (J i)) isOpen_univ (regular_univ hF)
      fun i => contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        (Initial.TensorLeaf.smooth P (J i)).contDiffOn))

/-- The divergence of a smooth compactly supported field has zero integral. -/
theorem divergence_zero {Y : TangentField X X} (hY : SmoothOn Y univ)
    (hc : IsCompact (vectorSupport Y)) :
    Integrable (P.riemannian.divergence Y) P.μ ∧ ∫ x, P.riemannian.divergence Y x ∂P.μ = 0 := by
  have h := P.riemannian.toSmoothMetric.global_parts (EuclideanSpace.basisFun (Fin 2) ℝ)
    (φ := fun _ => 1) ((contMDiffOn_univ.mp hY).of_le (by simp)) contMDiff_const
    (hc.of_isClosed_subset ((isClosed_tsupport _).inter isClosed_closure) inter_subset_right)
  have hd (x : X) : mvfderiv I₀ (fun _ : X => (1:ℝ)) x (Y x) = 0 := by
    simp [mvfderiv,mfderiv_const]
  simp only [one_mul,hd,integral_zero,neg_zero] at h
  rw [← P.volume_eq]
  exact ⟨h.1,h.2.2⟩

/-- A nonnegative function bounded by `D + G` has at most the integral of `G`
when `D` has zero integral. No measurability of `G` is needed. -/
theorem lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {D G N : α → ℝ}
    (hD : Integrable D μ) (h₀ : ∫ x, D x ∂μ = 0) (hN : ∀ x, 0 ≤ N x) (hG : ∀ x, 0 ≤ G x)
    (h : ∀ x, N x ≤ D x + G x) :
    ∫⁻ x, ENNReal.ofReal (N x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ := by
  have hp := hD.1.aemeasurable.ennreal_ofReal
  have hm : AEMeasurable (fun x => ENNReal.ofReal (-D x)) μ :=
    hD.neg.1.aemeasurable.ennreal_ofReal
  have he : ∫⁻ x, ENNReal.ofReal (D x) ∂μ = ∫⁻ x, ENNReal.ofReal (-D x) ∂μ := by
    have hi := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hD
    rw [h₀,eq_comm,sub_eq_zero] at hi
    exact (ENNReal.toReal_eq_toReal_iff' hD.lintegral_lt_top.ne hD.neg.lintegral_lt_top.ne).mp hi
  have hs : ∫⁻ x, ENNReal.ofReal (N x) ∂μ + ∫⁻ x, ENNReal.ofReal (-D x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (G x) ∂μ + ∫⁻ x, ENNReal.ofReal (D x) ∂μ := by
    rw [← lintegral_add_right' _ hm,← lintegral_add_right' _ hp]
    refine lintegral_mono fun x => ?_
    dsimp only
    rcases le_total 0 (D x) with hx | hx
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx),add_zero,← ENNReal.ofReal_add (hG x) hx]
      exact ENNReal.ofReal_le_ofReal ((h x).trans_eq (add_comm _ _))
    · rw [ENNReal.ofReal_of_nonpos hx,add_zero,← ENNReal.ofReal_add (hN x) (neg_nonneg.mpr hx)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [h x])
  rw [he] at hs
  exact (ENNReal.add_le_add_iff_right hD.neg.lintegral_lt_top.ne).mp hs

/-- The right side of the squared estimate on one leaf. -/
def density (F : X → Tensor X 0 (n+1)) (x : X) : ℝ :=
  metricNorm (sectionFlat P x) (alternate (spatialGradient P F x)) ^ 2 +
    2 * metricNorm (sectionFlat P x) (tracePair (sectionFlat P x) (spatialGradient P F x)) ^ 2 +
    currentCost n * (|gauss P.riemannian x| * metricNorm (sectionFlat P x) (F x) ^ 2)

theorem density_nonneg (F : X → Tensor X 0 (n+1)) (x : X) : 0 ≤ density P F x := by
  have := currentCost_pos n
  unfold density
  positivity

theorem slope_le {c : ℝ} (hc : ∀ x, ‖fderiv ℝ q x‖ ≤ c) (x : X) :
    ∑ i, mvfderiv I₀ q x (Initial.TensorLeaf.e P x i) ^ 2 ≤ 2 * (K * c ^ 2) := by
  let e := Initial.TensorLeaf.e P x
  have h (i : Fin 2) : mvfderiv I₀ q x (e i) ^ 2 ≤ K * c ^ 2 := by
    have hv : mvfderiv I₀ q x (e i) = fderiv ℝ q x (e i) := by
      simp only [mvfderiv,mfderiv_eq_fderiv]
      rfl
    have hb := (P.bounds x (e i)).1
    rw [Initial.TensorLeaf.ortho,if_pos rfl,inv_mul_le_iff₀ P.pos,mul_one] at hb
    have hn : |fderiv ℝ q x (e i)| ≤ c * ‖e i‖ :=
      ((fderiv ℝ q x).le_opNorm (e i)).trans (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _))
    rw [hv,← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hn 2).trans ?_
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg c)
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

/-- One cutoff, before the radius goes to infinity. -/
theorem cutoff (hF : Regular F) (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q)
    (hr : ∀ x, q x ∈ Icc (0:ℝ) 1) {c : ℝ} (hc : ∀ x, ‖fderiv ℝ q x‖ ≤ c) :
    ∫⁻ x, ENNReal.ofReal (metricNorm (sectionFlat P x)
        (spatialGradient P (fun y => q y • F y) x) ^ 2) ∂P.μ ≤
      ∫⁻ x, ENNReal.ofReal (density P F x) ∂P.μ + ENNReal.ofReal (12 * (K * c ^ 2)) *
        ∫⁻ x, ENNReal.ofReal (metricNorm (sectionFlat P x) (F x) ^ 2) ∂P.μ := by
  have hK := P.pos
  have hf := regular_univ hF
  have hm : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ q := hq.contMDiff
  let Y : TangentField X X := vector P.riemannian basis 0 (q • fun y : X => F y)
  have hs : SmoothOn Y univ := vector_smooth P.riemannian 0 (regular_smul hf hm)
  have hz := divergence_zero P hs (hk.of_isClosed_subset isClosed_closure
    (closure_mono fun x hx h => hx (vector_zero P.riemannian (p := x) (by
      rw [Pi.smul_apply',h,zero_smul]
      rfl))))
  have hl (x : X) : metricNorm (sectionFlat P x) (spatialGradient P (fun y => q y • F y) x) ^ 2 ≤
      P.riemannian.divergence Y x + (density P F x + 12 * (K * c ^ 2) *
        metricNorm (sectionFlat P x) (F x) ^ 2) := by
    have hp : metricNorm (sectionFlat P x) (spatialGradient P (fun y => q y • F y) x) ^ 2 ≤
        P.riemannian.divergence Y x + density P F x +
          6 * ((∑ i, mvfderiv I₀ q x (Initial.TensorLeaf.e P x i) ^ 2) *
            metricNorm (sectionFlat P x) (F x) ^ 2) :=
      pointwise P.riemannian hf hm (hr x) (Initial.TensorLeaf.e P x) (Initial.TensorLeaf.ortho P x)
    have hl := mul_le_mul_of_nonneg_right (slope_le P hc x)
      (sq_nonneg (metricNorm (sectionFlat P x) (F x)))
    linarith only [hp,hl]
  have hw (x : X) : ENNReal.ofReal (density P F x + 12 * (K * c ^ 2) *
      metricNorm (sectionFlat P x) (F x) ^ 2) = ENNReal.ofReal (density P F x) +
        ENNReal.ofReal (12 * (K * c ^ 2)) *
          ENNReal.ofReal (metricNorm (sectionFlat P x) (F x) ^ 2) := by
    rw [ENNReal.ofReal_add (density_nonneg P F x) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  have hv : Measurable fun x => ENNReal.ofReal (metricNorm (sectionFlat P x) (F x) ^ 2) :=
    (square_smooth P hF).continuous.measurable.ennreal_ofReal
  refine (lintegral_le hz.1 hz.2 (fun _ => sq_nonneg _) (fun x => ?_) hl).trans_eq ?_
  · have := density_nonneg P F x
    positivity
  · rw [lintegral_congr hw,lintegral_add_right _ (hv.const_mul _),lintegral_const_mul _ hv]

/-- The derivative does not change where the cutoff is one nearby. -/
theorem gradient_eq (hF : Regular F) (hq : ContDiff ℝ ∞ q) {x : X} (h₁ : q =ᶠ[𝓝 x] fun _ => 1) :
    metricNorm (sectionFlat P x) (spatialGradient P (fun y => q y • F y) x) ^ 2 =
      metricNorm (sectionFlat P x) (spatialGradient P F x) ^ 2 := by
  let e := Initial.TensorLeaf.e P x
  have hd (v : X) : mvfderiv I₀ q x v = 0 := by
    have hf : fderiv ℝ q x = 0 := h₁.fderiv_eq.trans (fderiv_const_apply _)
    simp only [mvfderiv,mfderiv_eq_fderiv,hf]
    rfl
  have hj (i j : Fin 2) (I : Fin n → Fin 2) :
      jet e (spatialGradient P (fun y => q y • F y) x) i j I =
        jet e (spatialGradient P F x) i j I := by
    refine (jet_smul P.riemannian e (regular_univ hF) (q := q) hq.contMDiff i j I).trans ?_
    refine (congrArg₂ (· + ·) (mul_eq_zero_of_left (hd _) _) ?_).trans (zero_add _)
    rw [h₁.eq_of_nhds]
    exact one_mul _
  rw [jet_sq _ e (Initial.TensorLeaf.ortho P x),jet_sq _ e (Initial.TensorLeaf.ortho P x)]
  simp only [hj]

/-- **The squared Hodge estimate on one plane**, for any smooth covariant
field in the L² space of the section area. -/
theorem leaf (hF : Regular F)
    (h₂ : ∫⁻ x, ENNReal.ofReal (metricNorm (sectionFlat P x) (F x) ^ 2) ∂P.μ < ⊤) :
    ∫⁻ x, ENNReal.ofReal (metricNorm (sectionFlat P x) (spatialGradient P F x) ^ 2) ∂P.μ ≤
      ∫⁻ x, ENNReal.ofReal (density P F x) ∂P.μ := by
  obtain ⟨χ,hχ,hk,-,hv,-,-,hb,-⟩ := dilated_cutoff 2
  let B := ⨆ x, ‖fderiv ℝ χ x‖
  let A := ∫⁻ x, ENNReal.ofReal (density P F x) ∂P.μ
  let M := ∫⁻ x, ENNReal.ofReal (metricNorm (sectionFlat P x) (F x) ^ 2) ∂P.μ
  let N := fun x => ENNReal.ofReal (metricNorm (sectionFlat P x) (spatialGradient P F x) ^ 2)
  have hm (m : ℕ) : (0:ℝ) < m+1 := by positivity
  have hball (k m : ℕ) (hkm : k ≤ m) : ∫⁻ x in ball (0:X) (k+1), N x ∂P.μ ≤
      A + ENNReal.ofReal (12 * (K * (((m:ℝ)+1)⁻¹ * B) ^ 2)) * M := by
    let q : X → ℝ := fun y => χ (((m:ℝ)+1)⁻¹ • y)
    have hq : ContDiff ℝ ∞ q := hχ.comp (contDiff_const_smul _)
    refine le_trans ?_ (cutoff P hF hq (hk.comp_smul (inv_ne_zero (hm m).ne'))
      (fun x => (hv _).1) (fun x => fderiv_dilate_le (hχ.differentiable (by simp)) hb (hm m) x))
    refine (setLIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans_le
      (setLIntegral_le_lintegral _ _)
    have hx' : ‖x‖ < m+1 := (mem_ball_zero_iff.mp hx).trans_le (by
      exact_mod_cast Nat.add_le_add_right hkm 1)
    refine congrArg ENNReal.ofReal (gradient_eq P hF hq ?_).symm
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx'] with y hy
    refine (hv _).2.1 ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hm m).le),inv_mul_le_iff₀ (hm m),mul_one]
    exact (show ‖y‖ < m+1 from hy).le
  have ht : Tendsto (fun m : ℕ => A + ENNReal.ofReal (12 * (K * (((m:ℝ)+1)⁻¹ * B) ^ 2)) * M)
      atTop (𝓝 A) := by
    have h₀ : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h₁ := (((h₀.mul_const B).pow 2).const_mul K).const_mul 12
    have h₃ := ENNReal.Tendsto.mul_const (b := M) (ENNReal.tendsto_ofReal h₁) (Or.inr h₂.ne)
    simpa using h₃.const_add A
  have hu : (⋃ k : ℕ, ball (0:X) (k+1)) = univ := iUnion_ball_nat_succ 0
  rw [← setLIntegral_univ,← hu,setLIntegral_iUnion_of_directed _
    (directed_of_isDirected_le fun a c hac => ball_subset_ball (by gcongr))]
  exact iSup_le fun k => ge_of_tendsto ht ((eventually_ge_atTop k).mono (hball k))

end Curvature.Optical.PlaneHodge
