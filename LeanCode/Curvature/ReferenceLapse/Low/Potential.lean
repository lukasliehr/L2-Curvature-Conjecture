import Curvature.Calculus.LapseEnergy.Order
import Curvature.Geometry.OpenVolume
import Curvature.Green.LogLapse.Weight
import Curvature.ReferenceLapse.Low.Testing

/-!
# A one-sided bound for a factored Poisson source

Lemma `st:a20-reference-potential:supremum`. For a source `s` of mass one the identity of
`Low.Testing` and the Green weight for a length with smooth square bound the average `∫ su` by
`(16/√3)S³‖d‖₂‖Y‖₂`. A point where `u` exceeds the bound would have a neighbourhood whose normalized
indicator contradicts this. The bundle and tensor forms follow from `Low.Length`.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic.ReferenceLapse (Background.L₁ Background.cutoff_bounds)
open Harmonic (X laplacian volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound)
open Green (Source UnitSource inverse inverse_nonneg)
open Green.LogLapse (gradient_pair_le weightCost weight_bound)
open GlobalChart (sobolevFactor)
open MetricWeights (Comparable)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {h d Y u : M → ℝ} {Λ : ℝ}

local notation "ν" => volumeMeasure hg

/-- The constant `(16/√3)S³` with `S = (4/√3)Λ^(3/2)`. -/
def potentialFactor (Λ : ℝ) : ℝ := 16 / √3 * sobolevFactor Λ ^ 3

/-- The bound for an average with a source of mass one supported in a fixed ball. -/
theorem source_bound [T2Space M] (hS : SobolevBound hg (sobolevFactor Λ)) {s : Source hg}
    (hs : UnitSource s) (c : Diffeomorph I I M X ∞) (hΛ : 1 ≤ Λ)
    (hc : Comparable (GlobalChart.metric g c) Λ) (H : Length hg h d) (mh : MemLp h 2 ν)
    (md : MemLp d 2 ν) (mY : MemLp Y 2 ν) (hY : ∀ x, 0 ≤ Y x) (hu : ContMDiff I ℝ₀ ∞ u)
    (mu : MemLp u 6 ν) (mdu : MemLp (hg.differentialNorm u) 2 ν)
    (hl : ∀ᵐ x ∂ν, -laplacian hg u x ≤ h x * Y x)
    (hr : ∀ᶠ m : ℕ in atTop, ∀ᵐ x ∂ν, s x * (cutoff c (m+1) x * u x) = s x * u x) :
    (∫ x, s x * u x ∂ν) ≤ potentialFactor Λ * N ν 2 d * N ν 2 Y := by
  set S := sobolevFactor Λ
  let U := (inverse hS s).value
  let L := √Λ * Background.L₁
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _)
    (zero_le_one.trans Background.cutoff_bounds.1)
  have mU : MemLp U 6 ν := Lp.memLp _
  have mdU : MemLp (fun x => ‖(inverse hS s).differential x‖) 2 ν := (Lp.memLp _).norm
  obtain ⟨i₁,l₁⟩ := cutoff_error hg c hΛ hc mU mdu
  obtain ⟨i₂,l₂⟩ := cutoff_error hg c hΛ hc mu mdU
  have hU : ∀ᵐ x ∂ν, 0 ≤ U x := inverse_nonneg hS hs.nonnegative
  have hb (m : ℕ) : (∫ x, s x * (cutoff c (m+1) x * u x) ∂ν) ≤
      weightCost S (L/(m+1)) (N ν 2 h) (N ν 2 d) * N ν 2 Y +
        (∫ x, |U x| * hg.differentialNorm (cutoff c (m+1)) x * |hg.differentialNorm u x| ∂ν) +
        ∫ x, |u x| * hg.differentialNorm (cutoff c (m+1)) x *
          |‖(inverse hS s).differential x‖| ∂ν := by
    have hρ : (0:ℝ) < m+1 := by positivity
    have hχ := cutoff_smooth c (m+1:ℝ)
    have hχ₀ := cutoff_range c (m+1:ℝ)
    have hχc := cutoff_compact c hρ
    obtain ⟨j₁,j₂,j₃,e⟩ := cut_identity hS s hχ hχc hu
    have hw := weight_bound hS hs hχ hχc hχ₀ (cutoff_deriv c hg hΛ hc hρ)
      H.continuous_left.measurable H.nonneg H.bound H.smooth (fun _ => rfl) H.deriv
      (div_nonneg hL hρ.le) (N_nonneg h) (N_nonneg d) H.continuous.measurable
      (eLpNorm_eq mh).le (eLpNorm_eq md).le
    have hW : 0 ≤ weightCost S (L/(m+1)) (N ν 2 h) (N ν 2 d) :=
      Green.LogLapse.weightCost_nonneg hS.1 (div_nonneg hL hρ.le) (N_nonneg h) (N_nonneg d)
    have mW : MemLp (fun x => |U x * (cutoff c (m+1) x * h x)|) 2 ν :=
      MemLp.abs ⟨mU.1.mul (hχ.continuous.mul H.continuous_left).aestronglyMeasurable,
        hw.trans_lt ENNReal.ofReal_lt_top⟩
    obtain ⟨i₃,b₃⟩ := integral_mul_le ENNReal.inv_two_add_inv_two mW mY
      (fun _ => abs_nonneg _) hY
    have t₁ : -(∫ x, U x * (cutoff c (m+1) x * laplacian hg u x) ∂ν) ≤
        weightCost S (L/(m+1)) (N ν 2 h) (N ν 2 d) * N ν 2 Y := by
      rw [← integral_neg]
      refine (integral_mono_ae j₁.neg i₃ ?_).trans (b₃.trans
        (mul_le_mul_of_nonneg_right (N_le hW ?_) (N_nonneg _)))
      · filter_upwards [hU,hl] with x h₁ h₂
        have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg h₁ (hχ₀ x).1)
        rw [abs_of_nonneg (mul_nonneg h₁ (mul_nonneg (hχ₀ x).1 (H.nonneg x)))]
        change -(U x * (cutoff c (m+1) x * laplacian hg u x)) ≤ _
        linarith only [h₃]
      · refine le_of_eq_of_le ?_ hw
        exact eLpNorm_norm fun x => U x * (cutoff c (m+1) x * h x)
    have t₂ : -(∫ x, U x * mvfderiv I (cutoff c (m+1)) x (gradient I g u x) ∂ν) ≤
        ∫ x, |U x| * hg.differentialNorm (cutoff c (m+1)) x * |hg.differentialNorm u x| ∂ν := by
      rw [← integral_neg]
      refine integral_mono j₂.neg (i₁ m) fun x => (neg_le_abs _).trans ?_
      rw [abs_mul,mul_assoc,abs_of_nonneg (hg.differentialNorm_nonneg u x)]
      exact mul_le_mul_of_nonneg_left (gradient_pair_le hg _ _ x) (abs_nonneg _)
    have t₃ := integral_mono j₃ (i₂ m) fun x => (le_abs_self _).trans (by
      rw [abs_mul,mul_assoc,abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((pair_le hS s _ x).trans_eq (mul_comm _ _)) (abs_nonneg _))
    rw [e]
    linarith only [t₁,t₂,t₃]
  have hq : Tendsto (fun m : ℕ => L/(m+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim := ((((((hq.mul_const (N ν 2 h)).const_add (N ν 2 d)).const_mul
    (16 / √3 * S ^ 3)).mul_const (N ν 2 Y)).add l₁).add l₂)
  rw [zero_mul,add_zero,add_zero,add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [hr] with m hm
  exact (integral_congr_ae hm).symm.trans_le (hb m)

/-- The one-sided bound at every point, for a length with smooth square. -/
theorem potential_upper
    (c : Diffeomorph I I M X ∞) (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ)
    (H : Length hg h d) (mh : MemLp h 2 ν) (md : MemLp d 2 ν) (mY : MemLp Y 2 ν)
    (hY : ∀ x, 0 ≤ Y x) (hu : ContMDiff I ℝ₀ ∞ u) (mu : MemLp u 6 ν)
    (mdu : MemLp (hg.differentialNorm u) 2 ν)
    (hl : ∀ᵐ x ∂ν, -laplacian hg u x ≤ h x * Y x) (x₀ : M) :
    u x₀ ≤ potentialFactor Λ * N ν 2 d * N ν 2 Y := by
  letI := GlobalChart.hausdorff c
  have hS := GlobalChart.sobolevBound c hg hΛ hc
  letI : (ν).IsOpenPosMeasure := (hg.open_volume (EuclideanSpace.basisFun (Fin 3) ℝ)).2
  haveI : ENNReal.HolderConjugate (6/5) 6 :=
    ENNReal.HolderConjugate.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  by_contra hn
  obtain ⟨a,ha,hx⟩ := exists_between (not_le.mp hn)
  let B : Set M := {x | a < u x} ∩ {x | ‖c x‖ < ‖c x₀‖+1}
  have hB : IsOpen B := (isOpen_lt continuous_const hu.continuous).inter
    (isOpen_lt c.continuous.norm continuous_const)
  have h₀ : ‖c x₀‖ < ‖c x₀‖+1 := lt_add_one _
  have hp : 0 < ν B := hB.measure_pos ν ⟨x₀,hx,h₀⟩
  have ht : ν B < ⊤ := (measure_mono inter_subset_right).trans_lt
    ((ball_measure c hg hΛ hc (by positivity)).trans_lt ENNReal.ofReal_lt_top)
  have hr : 0 < (ν).real B := ENNReal.toReal_pos hp.ne' ht.ne
  let v := ((ν).real B)⁻¹
  have hv : 0 < v := inv_pos.mpr hr
  have ms (p : ℝ≥0∞) : MemLp (B.indicator fun _ => v) p ν :=
    memLp_indicator_const p hB.measurableSet v (.inr ht.ne)
  let s : Source hg := (ms (6/5)).toLp _
  have es : ⇑s =ᵐ[ν] B.indicator fun _ => v := MemLp.coeFn_toLp _
  have mass : ∫ x, s x ∂ν = 1 := by
    rw [integral_congr_ae es,integral_indicator hB.measurableSet,setIntegral_const,smul_eq_mul]
    exact mul_inv_cancel₀ hr.ne'
  have hs : UnitSource s := by
    refine ⟨?_,(memLp_one_iff_integrable.mp (ms 1)).congr es.symm,mass⟩
    filter_upwards [es] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => hv.le) x
  have hq : ∀ᶠ m : ℕ in atTop, ∀ᵐ x ∂ν, s x * (cutoff c (m+1) x * u x) = s x * u x := by
    filter_upwards [eventually_ge_atTop ⌈‖c x₀‖⌉₊] with m hm
    filter_upwards [es] with x hx
    rw [hx]
    by_cases hb : x ∈ B
    · have h₁ : ‖c x₀‖ ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
      have h₂ : ‖c x‖ < ‖c x₀‖+1 := hb.2
      rw [cutoff_one c (by positivity) (by linarith),one_mul]
    · rw [indicator_of_notMem hb,zero_mul,zero_mul]
  have hb := source_bound hS hs c hΛ hc H mh md mY hY hu mu mdu hl hq
  have hi : Integrable (fun x => s x * u x) ν := (Lp.memLp s).integrable_mul mu
  have hj : ∀ᵐ x ∂ν, s x * a ≤ s x * u x := by
    filter_upwards [es] with x hx
    rw [hx]
    by_cases hb : x ∈ B
    · rw [indicator_of_mem hb]
      exact mul_le_mul_of_nonneg_left (le_of_lt hb.1) hv.le
    · rw [indicator_of_notMem hb,zero_mul,zero_mul]
  have hh := integral_mono_ae (hs.integrable.mul_const a) hi hj
  rw [integral_mul_const,mass,one_mul] at hh
  exact (ha.trans_le hh).not_ge hb

/-- The absolute bound at every point, for a length with smooth square. -/
theorem potential_abs
    (c : Diffeomorph I I M X ∞) (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ)
    (H : Length hg h d) (mh : MemLp h 2 ν) (md : MemLp d 2 ν) (mY : MemLp Y 2 ν)
    (hY : ∀ x, 0 ≤ Y x) (hu : ContMDiff I ℝ₀ ∞ u) (mu : MemLp u 6 ν)
    (mdu : MemLp (hg.differentialNorm u) 2 ν)
    (hl : ∀ᵐ x ∂ν, |laplacian hg u x| ≤ h x * Y x) (x : M) :
    |u x| ≤ potentialFactor Λ * N ν 2 d * N ν 2 Y := by
  have hv (x : M) (v : TangentSpace I x) : mvfderiv I (-u) x v = -1 * mvfderiv I u x v := by
    rw [mvfderiv_neg,neg_apply,neg_one_mul]
  have hd : hg.differentialNorm (-u) = hg.differentialNorm u := funext fun x => by
    rw [differentialNorm_scale hg (hv x),abs_neg,abs_one,one_mul]
  have mdv : MemLp (hg.differentialNorm (-u)) 2 ν := by rwa [hd]
  have hl₁ : ∀ᵐ x ∂ν, -laplacian hg (-u) x ≤ h x * Y x := by
    filter_upwards [hl] with x hx
    rw [Green.LapseEnergy.negative_laplacian hg hu,neg_neg]
    exact (le_abs_self _).trans hx
  have hl₂ : ∀ᵐ x ∂ν, -laplacian hg u x ≤ h x * Y x := by
    filter_upwards [hl] with x hx using (neg_le_abs _).trans hx
  have h₁ := potential_upper c hΛ hc H mh md mY hY hu.neg mu.neg mdv hl₁ x
  exact abs_le.mpr ⟨neg_le.mp h₁,potential_upper c hΛ hc H mh md mY hY hu mu mdu hl₂ x⟩

/-- Both bounds for a smooth covariant tensor field with its Levi-Civita derivative. -/
theorem potential_tensor {q : ℕ} {F : Tensor.Field X M 0 q} (c : Diffeomorph I I M X ∞)
    (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ) (hu : ContMDiff I ℝ₀ ∞ u)
    (mu : MemLp u 6 ν) (mdu : MemLp (hg.differentialNorm u) 2 ν)
    (hF : Tensor.RegularOn Initial.basis ∞ F univ) (mF : MemLp (fun x => hg.tensorNorm (F x)) 2 ν)
    (mD : MemLp (fun x => hg.tensorNorm
      (Tensor.covariantDerivative Initial.basis hg.toSmoothMetric F x)) 2 ν)
    (hY : ∀ x, 0 ≤ Y x) (mY : MemLp Y 2 ν) :
    let C := potentialFactor Λ * N ν 2 (fun x => hg.tensorNorm
      (Tensor.covariantDerivative Initial.basis hg.toSmoothMetric F x)) * N ν 2 Y
    ((∀ᵐ x ∂ν, -laplacian hg u x ≤ hg.tensorNorm (F x) * Y x) → ∀ x, u x ≤ C) ∧
      ((∀ᵐ x ∂ν, |laplacian hg u x| ≤ hg.tensorNorm (F x) * Y x) → ∀ x, |u x| ≤ C) :=
  ⟨potential_upper c hΛ hc (Length.tensor hg hF) mF mD mY hY hu mu mdu,
    potential_abs c hΛ hc (Length.tensor hg hF) mF mD mY hY hu mu mdu⟩

section Sections

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle A V]
    [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V I] [IsContMDiffRiemannianBundle I ∞ A V]
    {D : CovariantDerivative I A V} {F : ∀ x, V x}

/-- **Lemma** `st:a20-reference-potential:supremum`. The norm of `DX` is the full norm on
`T*M ⊗ V`, and the bounds hold at every point. -/
theorem potential_supremum (c : Diffeomorph I I M X ∞) (hΛ : 1 ≤ Λ)
    (hc : Comparable (GlobalChart.metric g c) Λ) (hu : ContMDiff I ℝ₀ ∞ u) (mu : MemLp u 6 ν)
    (mdu : MemLp (hg.differentialNorm u) 2 ν) (hD : Current.SmoothConnection D)
    (hm : D.IsMetricCompatible) (hF : ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞ (T% F))
    (mF : MemLp (fun x => ‖F x‖) 2 ν)
    (mD : MemLp (fun x => Elliptic.ReferenceLapse.covectorLength hg (D F x)) 2 ν)
    (hY : ∀ x, 0 ≤ Y x) (mY : MemLp Y 2 ν) :
    let C := 16 / √3 * (4 / √3 * Λ ^ (3/2:ℝ)) ^ 3 *
      (eLpNorm (fun x => Elliptic.ReferenceLapse.covectorLength hg (D F x)) 2 ν).toReal *
        (eLpNorm Y 2 ν).toReal
    ((∀ᵐ x ∂ν, -laplacian hg u x ≤ ‖F x‖ * Y x) → ∀ x, u x ≤ C) ∧
      ((∀ᵐ x ∂ν, |laplacian hg u x| ≤ ‖F x‖ * Y x) → ∀ x, |u x| ≤ C) :=
  ⟨potential_upper c hΛ hc (Length.section hg hD hm hF) mF mD mY hY hu mu mdu,
    potential_abs c hΛ hc (Length.section hg hD hm hF) mF mD mY hY hu mu mdu⟩

end Sections

end Curvature.ReferenceLapse
