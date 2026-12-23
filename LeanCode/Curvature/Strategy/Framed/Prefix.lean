import Curvature.Geometry.NormalLapse.EnergyPath
import Curvature.Strategy.Framed.Estimates.Charts
import Curvature.Strategy.Framed.Estimates.Low

/-!
# Low metric and lapse fields of a normal prefix

Lemma `st:fd180-3:low-prefix`. A maximal vacuum product on `[0,S] × ℝ³` with distortion at most
one and the bounds (B1) and (B3) of size m stays comparable to the Euclidean metric. Its lapse is a
continuously differentiable path in the energy space, and the reference lapse estimates give the
size m of the curvature, the second form and the rate of the lapse.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Green.LogLapse (K R)
open Harmonic (X volumeMeasure)
open LeafHessian (exp_comparison slab_evolution slabRate)
open MetricWeights (Comparable)
open ReferenceLapse
open Sobolev (ScalarEnergy classicalGradient)
open Sobolev.Homogeneous (Gradients)
open scoped Sobolev.Homogeneous

local notation "S" => 𝓘(ℝ,X)

set_option synthInstance.maxSize 1536

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ}

/-- The metrics of the leaves of a product with distortion at most d. -/
theorem distortion_comparison {d : ℝ} (hd : 0 ≤ d) (hD : B.distortion ≤ ENNReal.ofReal d)
    (ht : t ∈ Icc 0 s) (x v : X) :
    Real.exp (-(2*d)) * B.g (0,x) v v ≤ B.g (t,x) v v ∧
      B.g (t,x) v v ≤ Real.exp (2*d) * B.g (0,x) v v := by
  by_cases hv : v = 0
  · rw [hv]
    simp
  refine exp_comparison (f := fun r => B.g (r,x) v v) (a := fun r => slabRate B.product r x)
    ht hd (fun r hr => slab_evolution B.product hr x v v)
    (fun r hr => B.positive ⟨hr,mem_univ _⟩ v hv) (fun r hr => ?_)
    ((lintegral_mono_set (Icc_subset_Icc_right ht.2)).trans ((le_iSup (fun x : X =>
      ∫⁻ r in Icc 0 s, ENNReal.ofReal (slabRate B.product r x)) x).trans hD))
  have hn := B.n_pos (z := (r,x)) ⟨hr,mem_univ _⟩
  have h := ClassicalLapse.quadratic_bound (B.product.riemannian r hr)
    (NormalEquation.second B.product r) x v
  rw [slabRate,dif_pos (show r ∈ B.times.carrier from hr)]
  have h₁ := mul_le_mul_of_nonneg_left h hn.le
  change |(-2) * B.n (r,x) * _| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos hn,abs_neg,abs_two]
  calc _ = 2 * (B.n (r,x) * |NormalEquation.second B.product r x v v|) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ zero_le_two
    _ = _ := by
      change 2 * (B.n (r,x) * (_ * B.g (r,x) v v)) = 2 * (B.n (r,x) * _) * B.g (r,x) v v
      ring

/-- The spatial gradient of the lapse is a `C¹` path in `L²(dx)`, one-sided at both caps. -/
def GradientPath : Prop := ∃ G : ℝ → Gradients ℝ, ContDiffOn ℝ 1 G (Icc 0 s) ∧
  ∀ t ∈ Icc 0 s, G t =ᵐ[volume] classicalGradient fun x => B.n (t,x)

/-- The hypotheses of `st:fd180-3:low-prefix` for a product of size m. The sum in `spatial`
contains the spatial frame derivatives only, so it is at most the one in (B3). -/
structure LowPrefix (m : ℝ) : Prop where
  size : 0 < m
  vacuum : B.Vacuum
  maximal : B.Maximal
  initial : ∀ x v : X, 1/2 * ‖v‖^2 ≤ B.g (0,x) v v ∧ B.g (0,x) v v ≤ 3/2 * ‖v‖^2
  distortion : B.distortion ≤ 1
  curvature : B.mixed ⊤ 2 B.R ≤ ENNReal.ofReal m
  spatial : B.mixed ⊤ 2 B.pairs + B.mixed ⊤ 2 (B.d B.pairs) ≤ ENNReal.ofReal m
  limit : ∀ t ∈ Icc 0 s, Tendsto (fun x => B.n (t,x)) (cocompact X) (𝓝 1)
  path : B.GradientPath

end Framed

/-- The comparison constant `Λ = 2 exp 2`. -/
def prefixRatio : ℝ := 2 * Real.exp 2

theorem one_le_prefixRatio : 1 ≤ prefixRatio := by
  have h := Real.add_one_le_exp (2:ℝ)
  rw [prefixRatio]
  linarith

namespace Framed.LowPrefix

variable {s m : ℝ} {B : Framed s} (H : B.LowPrefix m) {t : ℝ}

include H

theorem comparable (ht : t ∈ Icc 0 s) : Comparable (B.leafMetric t) prefixRatio := fun x v => by
  have h := B.distortion_comparison zero_le_one
    (H.distortion.trans_eq ENNReal.ofReal_one.symm) ht x v
  obtain ⟨h₁,h₂⟩ := H.initial x v
  rw [mul_one] at h
  have hv := sq_nonneg ‖v‖
  have he := Real.exp_pos (2:ℝ)
  change _ ≤ B.g (t,x) v v ∧ B.g (t,x) v v ≤ _
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans h.1)
    rw [prefixRatio,mul_inv,Real.exp_neg]
    ring
  · refine h.2.trans ((mul_le_mul_of_nonneg_left h₂ he.le).trans ?_)
    rw [prefixRatio]
    nlinarith only [mul_nonneg he.le hv]

/-- The defect of the lapse as a path in the energy space, with its derivative. -/
theorem energy_path : ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 s) ∧
    (∀ t ∈ Icc 0 s, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - B.n (t,x)) ∧
    ∀ t ∈ Icc 0 s, ScalarEnergy.value (derivWithin w (Icc 0 s) t) =ᵐ[volume]
      fun x => -B.rate t x := by
  obtain ⟨G,hG,he⟩ := H.path
  obtain ⟨w,hw,hv,-,hd⟩ := Hilbert.NormalLapse.lapse_path B.length B.lapse_smooth H.limit hG he
  refine ⟨w,hw,hv,fun t ht => (hd t ht).trans (.of_forall fun x => congrArg Neg.neg ?_)⟩
  have h := (B.lapse_smooth.differentiableOn (by simp) (t,x) ⟨ht,mem_univ _⟩).hasFDerivWithinAt
  have hm : MapsTo (fun r : ℝ => (r,x)) (Icc 0 s) (slab s) := fun _ hr => ⟨hr,mem_univ _⟩
  exact ((h.comp_hasDerivWithinAt t ((hasDerivAt_id t).prodMk
    (hasDerivAt_const t x)).hasDerivWithinAt hm).derivWithin
      (uniqueDiffOn_Icc B.length t ht)).symm

theorem energyPath : B.EnergyPath := by
  obtain ⟨w,hw,hv,-⟩ := H.energy_path
  exact ⟨w,hw,hv⟩

/-- The input of the estimates on one leaf, at both caps too. -/
theorem leaf_input (ht : t ∈ Icc 0 s) : B.LeafBound prefixRatio (2*m) t := by
  have h₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have b₁ := B.leaf_bound (fun i => (B.R_smooth i).continuousOn) (p := 2) (by norm_num) ht
  have b₂ := B.leaf_bound (fun i => (B.pairs_smooth i).continuousOn) (p := 2) (by norm_num) ht
  have b₃ := B.leaf_bound (fun i => (B.d_smooth B.pairs_smooth i).continuousOn) (p := 2)
    (by norm_num) ht
  rw [h₂] at b₁ b₂ b₃
  have hm := H.size.le
  have hq : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  have hf {a : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal m) :
      ENNReal.ofReal √2 * a ≤ ENNReal.ofReal (2*m) := by
    rw [ENNReal.ofReal_mul zero_le_two]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hq) ha
  refine ⟨ht,one_le_prefixRatio,by linarith,H.comparable ht,(b₁.trans H.curvature).trans
    (ENNReal.ofReal_le_ofReal (by linarith)),?_,?_⟩
  · rw [B.leafNorm_factor (Real.sqrt_nonneg 2) ht fun z hz => B.spatial_len hz]
    exact hf (b₂.trans (le_self_add.trans H.spatial))
  · rw [B.leafNorm_factor (Real.sqrt_nonneg 2) ht fun z hz => B.d_spatial_len hz]
    exact hf (b₃.trans (le_add_self.trans H.spatial))

end Framed.LowPrefix

/-- The constants of the lemma. -/
def prefixThreshold : ℝ := lapseThreshold prefixRatio / (2 * leafFactor prefixRatio)

def prefixCost : ℝ := 2 * leafFactor prefixRatio +
  4 * diffFactor prefixRatio * leafFactor prefixRatio +
  9 * (4 / √3 * prefixRatio ^ (3/2:ℝ)) ^ 3 * (2 * leafFactor prefixRatio) ^ 2

theorem prefixThreshold_mem : 0 < prefixThreshold ∧ prefixThreshold ≤ 1/8 := by
  have h₁ := leafFactor_ge one_le_prefixRatio
  have h₂ := lapseThreshold_pos one_le_prefixRatio
  have h₃ := lapseThreshold_le prefixRatio
  refine ⟨div_pos h₂ (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

theorem diffFactor_nonneg {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 ≤ diffFactor Λ := by
  have hS₀ : 0 ≤ GlobalChart.sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  have hE₀ := rateFactor_nonneg hΛ
  have hC₀ := cubicFactor_nonneg hΛ
  have hl₀ := lowFactor_nonneg hΛ
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  unfold diffFactor
  positivity

theorem one_le_prefixCost : 1 ≤ prefixCost := by
  have h₁ := leafFactor_ge one_le_prefixRatio
  have h₂ := diffFactor_nonneg one_le_prefixRatio
  have h₃ : 0 ≤ prefixRatio := zero_le_one.trans one_le_prefixRatio
  have h₄ : 0 ≤ 4 * diffFactor prefixRatio * leafFactor prefixRatio := by positivity
  have h₅ : 0 ≤ 9 * (4 / √3 * prefixRatio ^ (3/2:ℝ)) ^ 3 * (2 * leafFactor prefixRatio) ^ 2 := by
    positivity
  rw [prefixCost]
  linarith

/-- The bounds on one leaf, with the explicit constant. -/
theorem Framed.LowPrefix.leaf {s m : ℝ} {B : Framed s} (H : B.LowPrefix m)
    (hm : m ≤ prefixThreshold) {t : ℝ} (ht : t ∈ Icc 0 s) :
    let hg := B.leaf_riemannian ht
    let μ := volumeMeasure hg
    (∀ x, 1/2 ≤ B.n (t,x) ∧ B.n (t,x) ≤ 1) ∧
    B.leafNorm t 2 B.R + eLpNorm (R hg) 2 μ + tensorH1 hg (B.leafK t) +
      eLpNorm (hg.differentialNorm fun x => B.dT B.n (t,x)) 2 μ ≤
        ENNReal.ofReal (prefixCost * m) ∧
    (∀ x, |1 - B.n (t,x)| ≤ prefixCost * m^2) ∧
    eLpNorm (hg.differentialNorm fun x => Real.log (B.n (t,x))) ⊤ μ ≤
      ENNReal.ofReal (prefixCost * m) := by
  intro hg μ
  have hΛ := one_le_prefixRatio
  have hm₀ := H.size.le
  have hL := leafFactor_ge hΛ
  have hL₀ : 0 < leafFactor prefixRatio := by linarith
  have hd₀ := diffFactor_nonneg hΛ
  have hΛ₀ : 0 ≤ prefixRatio := zero_le_one.trans hΛ
  have hm₁ : 2*m ≤ 1 := by linarith [prefixThreshold_mem.2]
  set η := leafFactor prefixRatio * (2*m) with hη
  have hη₀ : 0 ≤ η := by positivity
  have hη₁ : η ≤ lapseThreshold prefixRatio := by
    have h := (le_div_iff₀ (by linarith)).mp hm
    linarith
  have L := H.leaf_input ht
  have hs := L.leaf_sum H.vacuum H.maximal hm₁
  have hb : eLpNorm (R hg) 2 μ + tensorH1 hg (B.leafK t) ≤ ENNReal.ofReal η := by
    refine le_trans ?_ hs
    rw [add_assoc]
    exact le_add_self
  obtain ⟨hr,b₁,b₂,-,-,-,hd⟩ := differentiated_bounds hΛ hη₀ hη₁ (B.product_vacuum H.vacuum)
    (B.product_maximal H.maximal) H.energyPath ht (H.comparable ht) (H.limit t ht) hb
  set q : ℝ := 9 * (4 / √3 * prefixRatio ^ (3/2:ℝ)) ^ 3 with hq
  have hq₀ : 0 ≤ q := by positivity
  have p₁ : 0 ≤ leafFactor prefixRatio * m := by positivity
  have p₂ : 0 ≤ diffFactor prefixRatio * leafFactor prefixRatio * m := by positivity
  have p₃ : 0 ≤ q * (2 * leafFactor prefixRatio) ^ 2 * m := by positivity
  refine ⟨hr,?_,fun x => ?_,?_⟩
  · have hT : (fun x : X => B.dT B.n (t,x)) =
        fun x => NormalEquation.lapseRate B.product t x / B.n (t,x) := funext (B.dT_lapse ht)
    have h := add_le_ofReal hη₀ (mul_nonneg hd₀ hη₀) hs
      ((congrArg (fun f => eLpNorm (hg.differentialNorm f) 2 μ) hT).trans_le (le_add_self.trans b₁))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [prefixCost,← hq,hη]
    linarith
  · have h₀ : 0 ≤ 1 - B.n (t,x) := (hd x).1
    rw [abs_of_nonneg h₀]
    refine (hd x).2.trans ?_
    have h₁ : q * η^2 = q * (2 * leafFactor prefixRatio) ^ 2 * m^2 := by
      rw [hη]
      ring
    rw [h₁,prefixCost,← hq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg m)
    have h₂ : 0 ≤ 4 * diffFactor prefixRatio * leafFactor prefixRatio := by positivity
    linarith
  · have h₁ : eLpNorm (hg.differentialNorm fun x => B.n (t,x)) ⊤ μ ≤
        ENNReal.ofReal (diffFactor prefixRatio * η) := (le_add_self.trans le_self_add).trans b₂
    have h₂ : eLpNorm (hg.differentialNorm fun x => Real.log (B.n (t,x))) ⊤ μ ≤
        ENNReal.ofReal (2 * (diffFactor prefixRatio * η)) := by
      refine eLpNorm_scale zero_le_two (fun x => ?_) h₁
      have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
      have hn := B.n_pos hz
      have h : len (B.ds B.n) (t,x) = B.n (t,x) * len B.aa (t,x) := by
        rw [len,show (fun i => B.ds B.n i (t,x)) = fun i => B.n (t,x) * B.aa i (t,x) from
          funext fun i => B.ds_lapse hz i,arrayNorm_smul,abs_of_pos hn]
        rfl
      rw [B.log_len ht x,B.differential_len B.lapse_smooth ht x,h,abs_of_nonneg (len_nonneg _ _),
        abs_of_nonneg (mul_nonneg hn.le (len_nonneg _ _))]
      have h₃ : 1/2 * len B.aa (t,x) ≤ B.n (t,x) * len B.aa (t,x) :=
        mul_le_mul_of_nonneg_right (hr x).1 (len_nonneg B.aa (t,x))
      linarith only [h₃]
    refine h₂.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [prefixCost,← hq,hη]
    linarith

/-- **Lemma** `st:fd180-3:low-prefix`. The constants are chosen before the interval, the product
and its size. All leaf norms use the measure of the leaf, the curvature is the array of all frame
components, and the derivative of the path in the energy space is the class of `-∂ₜn`. The bound of
`1 - n` holds at every point. The restriction `S ≤ 1` is not used. -/
theorem low_prefix : ∃ C m₀ : ℝ, 1 ≤ C ∧ 0 < m₀ ∧ m₀ ≤ 1 ∧
    ∀ {s m : ℝ} (B : Framed s), m ≤ m₀ → B.LowPrefix m →
      (∀ t ∈ Icc 0 s, Comparable (B.leafMetric t) (2 * Real.exp 2)) ∧
      (∀ z ∈ slab s, 1/2 ≤ B.n z ∧ B.n z ≤ 1) ∧
      (∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 s) ∧
        (∀ t ∈ Icc 0 s, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - B.n (t,x)) ∧
        ∀ t ∈ Icc 0 s, ScalarEnergy.value (derivWithin w (Icc 0 s) t) =ᵐ[volume]
          fun x => -B.rate t x) ∧
      ∀ {t : ℝ} (ht : t ∈ Icc 0 s),
        let hg := B.leaf_riemannian ht
        let μ := volumeMeasure hg
        B.leafNorm t 2 B.R + eLpNorm (R hg) 2 μ + tensorH1 hg (B.leafK t) +
          eLpNorm (hg.differentialNorm fun x => B.dT B.n (t,x)) 2 μ ≤ ENNReal.ofReal (C*m) ∧
        (∀ x, |1 - B.n (t,x)| ≤ C*m^2) ∧
        eLpNorm (hg.differentialNorm fun x => Real.log (B.n (t,x))) ⊤ μ ≤ ENNReal.ofReal (C*m) :=
  ⟨prefixCost,prefixThreshold,one_le_prefixCost,prefixThreshold_mem.1,
    prefixThreshold_mem.2.trans (by norm_num),fun B hm H =>
      ⟨fun _ ht => H.comparable ht,fun z hz => (H.leaf hm hz.1).1 z.2,H.energy_path,
        fun ht => (H.leaf hm ht).2⟩⟩

end Curvature.Optical.Lapse
