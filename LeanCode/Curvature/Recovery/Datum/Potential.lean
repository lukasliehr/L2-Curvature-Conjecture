import Curvature.Coulomb.Data.SlotArrays
import Curvature.LeafHessian.Cutoff
import Curvature.LeafHessian.Geometry
import Curvature.Recovery.Datum.Product
import Curvature.Recovery.Order.Scalar

/-!
# Every normalized array is a potential

For Definition `st:fd178-1:datum`. There `B` is any smooth array of real `4×4` matrices with
`-ΔB = curl A` entrywise, `B(t) ∈ L⁶` and `dB(t) ∈ L²`. On a leaf comparable to the Euclidean
space a smooth weak solution with source zero in this class vanishes, since the test functions
`χ_ρ u` bound the energy in the ball of radius `ρ` by `‖u‖₆ ‖dχ_ρ‖₃` times the energy outside. So
the lowered entries of `B` are skew like those of `curl A`, and `B` is a `Cartan.Potential`.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Mat Setting Skew sign)
open Elliptic.ReferenceLapse (Background.L₁ Background.cutoff_bounds)
open Green (covectorLength pair)
open Harmonic (X volumeMeasure)
open LeafHessian (along)
open MetricWeights (Comparable)
open ReferenceLapse (cutoff cutoff_smooth cutoff_range cutoff_compact cutoff_one cutoff_zero
  cutoff_deriv cutoff_deriv_zero ball_measure)
open Strategy (WeakPoisson pairing)

local notation "S₃" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "z₀" => Diffeomorph.refl 𝓘(ℝ,X) X ∞

section Leaf

variable {b : BilinearField S₃ X} (hb : IsRiemannian S₃ b) {Λ : ℝ}

/-- The radial cutoffs have differentials bounded in `L³`, uniformly in the radius. -/
theorem cutoff_three (hΛ : 1 ≤ Λ) (hc : Comparable b Λ) : ∃ c : ℝ, ∀ m : ℕ,
    eLpNorm (covectorLength b (mvfderiv S₃ (cutoff z₀ (m + 1)))) 3 (volumeMeasure hb) ≤
      ENNReal.ofReal c := by
  have hc' : Comparable (GlobalChart.metric b z₀) Λ := by rwa [ReferenceLapse.chart_refl]
  have hL := Background.cutoff_bounds.1.trans' zero_le_one
  have hΛ₀ := zero_lt_one.trans_le hΛ
  set V : ℝ := Λ ^ (3/2:ℝ) * volume.real (ball (0 : X) 1) with hV
  have hV₀ : 0 ≤ V := by positivity
  refine ⟨(V * 27) ^ (3⁻¹:ℝ) * (√Λ * Background.L₁),fun m => ?_⟩
  set ρ : ℝ := (m:ℝ) + 1 with hρ
  have hρ₀ : 0 < ρ := by positivity
  set S : Set X := {p | ‖p‖ < 3*ρ}
  have hs : Function.support (covectorLength b (mvfderiv S₃ (cutoff z₀ ρ))) ⊆ S := by
    refine Function.support_subset_iff'.mpr fun x hx => ?_
    have hx' : 3*ρ ≤ ‖x‖ := not_lt.mp hx
    have ho : IsOpen {y : X | 2*ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hz : cutoff z₀ ρ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds (show 2*ρ < ‖x‖ by linarith)] with y hy
      exact cutoff_zero z₀ hρ₀ (le_of_lt hy)
    have he : mvfderiv S₃ (cutoff z₀ ρ) x = 0 :=
      (hz.mfderiv_eq («I» := S₃) (I' := ℝ₀)).trans (mvfderiv_const («I» := S₃) (0 : ℝ))
    simp [covectorLength,he]
  rw [← eLpNorm_restrict_eq_of_support_subset hs]
  have hd : ∀ᵐ x ∂(volumeMeasure hb).restrict S,
      ‖covectorLength b (mvfderiv S₃ (cutoff z₀ ρ)) x‖ ≤ √Λ * Background.L₁ / ρ :=
    .of_forall fun x => by
      rw [Real.norm_of_nonneg (LeafInverse.Frame.length_nonneg _ _),
        LeafHessian.length_differential hb]
      exact cutoff_deriv z₀ hb hΛ hc' hρ₀ x
  refine (eLpNorm_le_of_ae_bound hd).trans ?_
  rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat]
  have hm : volumeMeasure hb S ≤ ENNReal.ofReal (V * 27 * ρ ^ 3) := by
    refine (ball_measure z₀ hb hΛ hc' (by positivity)).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [← hV]
    ring
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hm (by norm_num)) _).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hr : (ρ ^ 3) ^ (3⁻¹:ℝ) = ρ := by
    rw [← Real.rpow_natCast ρ 3,← Real.rpow_mul hρ₀.le]
    norm_num
  rw [Real.mul_rpow (by positivity) (by positivity),hr]
  field_simp

/-- A smooth function in `L⁶` with differential in `L²` and weak Laplacian zero vanishes. -/
theorem harmonic_six (F : LeafInverse.Frame b) (hΛ : 1 ≤ Λ) (hc : Comparable b Λ) {u : X → ℝ}
    (hu : ContMDiff S₃ ℝ₀ ∞ u) (h₆ : MemLp u 6 (volumeMeasure hb))
    (h₂ : MemLp (covectorLength b (mvfderiv S₃ u)) 2 (volumeMeasure hb))
    (he : ∀ φ : X → ℝ, ContMDiff S₃ ℝ₀ ∞ φ → HasCompactSupport φ →
      ∫ x, pair b (mvfderiv S₃ u) (mvfderiv S₃ φ) x ∂volumeMeasure hb = 0) (x : X) : u x = 0 := by
  obtain ⟨c,hcut⟩ := cutoff_three hb hΛ hc
  set μ := volumeMeasure hb with hμ
  haveI : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => (hb.volumeMeasure_properties _).2.1 K hK⟩
  set L := covectorLength b (mvfderiv S₃ u) with hL
  have hLc : Continuous L := LeafHessian.length_continuous hb hu
  have hL₀ (x : X) : 0 ≤ L x := LeafInverse.Frame.length_nonneg _ _
  let ν : Measure X := μ.withDensity fun x => ‖L x‖ₑ ^ (2:ℝ)
  have hν {S : Set X} (hS : MeasurableSet S) : ν S = ∫⁻ x in S, ‖L x‖ₑ ^ (2:ℝ) ∂μ :=
    withDensity_apply _ hS
  have hfin : ν univ ≠ ⊤ := by
    rw [hν .univ,setLIntegral_univ]
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top h₂.2
    rw [ENNReal.toReal_ofNat] at h
    exact h.ne
  have hd {f : X → ℝ} (hf : ContMDiff S₃ ℝ₀ ∞ f) (x : X) : MDifferentiableAt S₃ ℝ₀ f x :=
    hf.mdifferentiable (by simp) x
  have key (m : ℕ) : ν {x | ‖x‖ ≤ m + 1} ≤
      ENNReal.ofReal c * eLpNorm u 6 μ * ν {x | (m:ℝ) + 1 ≤ ‖x‖} ^ (1/2:ℝ) := by
    have hρ : (0:ℝ) < m + 1 := by positivity
    set χ := cutoff z₀ (m + 1) with hχ'
    set D := covectorLength b (mvfderiv S₃ χ) with hD'
    have hχ : ContMDiff S₃ ℝ₀ ∞ χ := cutoff_smooth z₀ _
    have hk : HasCompactSupport χ := cutoff_compact z₀ hρ
    have hD : Continuous D := LeafHessian.length_continuous hb hχ
    have hp (x : X) : pair b (mvfderiv S₃ u) (mvfderiv S₃ fun y => χ y * u y) x =
        χ x * L x ^ 2 + u x * pair b (mvfderiv S₃ u) (mvfderiv S₃ χ) x := by
      rw [LeafHessian.pair_component F hb,LeafHessian.pair_component F hb,F.length_sq hb,
        Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change along F i u x * along F i (fun y => χ y * u y) x =
        χ x * along F i u x ^ 2 + u x * (along F i u x * along F i χ x)
      rw [LeafHessian.along_mul F (hd hχ x) (hd hu x)]
      ring
    have hq (x : X) : |pair b (mvfderiv S₃ u) (mvfderiv S₃ χ) x| ≤ L x * D x := by
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg (hL₀ x) (LeafInverse.Frame.length_nonneg _ _))
      rw [LeafHessian.pair_component F hb,mul_pow,F.length_sq hb,F.length_sq hb]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hz {x : X} (hx : x ∉ tsupport χ) : mvfderiv S₃ χ x = 0 :=
      ((notMem_tsupport_iff_eventuallyEq.mp hx).mfderiv_eq («I» := S₃) (I' := ℝ₀)).trans
        (mvfderiv_const («I» := S₃) (0 : ℝ))
    have hc₂ : Continuous fun x => u x * pair b (mvfderiv S₃ u) (mvfderiv S₃ χ) x := by
      simp only [LeafHessian.pair_component F hb]
      exact hu.continuous.mul (continuous_finsetSum _ fun i _ =>
        (LeafHessian.along_smooth F hb hu i).continuous.mul
          (LeafHessian.along_smooth F hb hχ i).continuous)
    have hi₁ : Integrable (fun x => χ x * L x ^ 2) μ :=
      (hχ.continuous.mul (hLc.pow 2)).integrable_of_hasCompactSupport hk.mul_right
    have hi₂ : Integrable (fun x => u x * pair b (mvfderiv S₃ u) (mvfderiv S₃ χ) x) μ :=
      hc₂.integrable_of_hasCompactSupport (.intro hk.isCompact fun x hx => by
        rw [pair,hz hx,map_zero,map_zero,mul_zero])
    have h₀ := he (fun y => χ y * u y) (hχ.mul hu) hk.mul_right
    simp only [hp] at h₀
    rw [integral_add hi₁ hi₂] at h₀
    set T : Set X := {x | (m:ℝ) + 1 ≤ ‖x‖}
    have hT : MeasurableSet T := measurableSet_le measurable_const measurable_norm
    have hS : MeasurableSet {x : X | ‖x‖ ≤ m + 1} :=
      measurableSet_le measurable_norm measurable_const
    haveI : ENNReal.HolderTriple 6 3 2 := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      norm_num⟩
    calc ν {x | ‖x‖ ≤ m + 1} = ∫⁻ x in {x | ‖x‖ ≤ m + 1}, ‖L x‖ₑ ^ (2:ℝ) ∂μ := hν hS
      _ ≤ ∫⁻ x, ENNReal.ofReal (χ x * L x ^ 2) ∂μ := by
          rw [← lintegral_indicator hS]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ {x : X | ‖x‖ ≤ m + 1}
          · rw [indicator_of_mem hx,show χ x = 1 from cutoff_one z₀ hρ hx,one_mul,
              Real.enorm_of_nonneg (hL₀ x),ENNReal.ofReal_rpow_of_nonneg (hL₀ x) zero_le_two,
              Real.rpow_two]
          · rw [indicator_of_notMem hx]
            exact bot_le
      _ = ENNReal.ofReal (∫ x, χ x * L x ^ 2 ∂μ) := (ofReal_integral_eq_lintegral_ofReal hi₁
          (.of_forall fun x => mul_nonneg (cutoff_range z₀ _ x).1 (sq_nonneg _))).symm
      _ ≤ ∫⁻ x, ‖u x * pair b (mvfderiv S₃ u) (mvfderiv S₃ χ) x‖ₑ ∂μ := by
          rw [eq_neg_of_add_eq_zero_left h₀]
          refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans ?_
          rw [← Real.enorm_eq_ofReal_abs]
          exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x, ‖u x * D x‖ₑ * T.indicator (fun x => ‖L x‖ₑ) x ∂μ := by
          refine lintegral_mono fun x => ?_
          have hD₀ : 0 ≤ D x := LeafInverse.Frame.length_nonneg _ _
          by_cases hx : x ∈ T
          · rw [indicator_of_mem hx,enorm_mul,enorm_mul,mul_assoc]
            refine mul_le_mul_right ?_ _
            rw [← enorm_mul,Real.enorm_eq_ofReal_abs,Real.enorm_of_nonneg (mul_nonneg hD₀ (hL₀ x))]
            exact ENNReal.ofReal_le_ofReal ((hq x).trans_eq (mul_comm _ _))
          · have h₁ : D x = 0 := by
              rw [hD',LeafHessian.length_differential hb]
              exact cutoff_deriv_zero z₀ hb hρ (not_le.mp hx)
            have h₃ := hq x
            rw [h₁,mul_zero] at h₃
            rw [abs_nonpos_iff.mp h₃,mul_zero,enorm_zero]
            exact bot_le
      _ ≤ (∫⁻ x, ‖u x * D x‖ₑ ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) *
          (∫⁻ x, T.indicator (fun x => ‖L x‖ₑ) x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ .two_two
          (hu.continuous.mul hD).measurable.enorm.aemeasurable
          (hLc.measurable.enorm.indicator hT).aemeasurable
      _ ≤ _ := by
          refine mul_le_mul' ?_ (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num))
          · have h₁ := LeafHessian.product_norm hb hu.continuous hD 6 3 2
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
              ENNReal.toReal_ofNat] at h₁
            exact h₁.trans ((mul_le_mul_right (hcut m) _).trans_eq (mul_comm _ _))
          · rw [hν hT,← lintegral_indicator hT]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ T
            · rw [indicator_of_mem hx,indicator_of_mem hx]
            · rw [indicator_of_notMem hx,indicator_of_notMem hx,ENNReal.zero_rpow_of_pos two_pos]
  have hU : ⋃ m : ℕ, {x : X | ‖x‖ ≤ m + 1} = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨⌈‖x‖⌉₊,show ‖x‖ ≤ ⌈‖x‖⌉₊ + 1 from
      (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hI : ⋂ m : ℕ, {x : X | (m:ℝ) + 1 ≤ ‖x‖} = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have h := (mem_iInter.mp hx ⌈‖x‖⌉₊).trans (Nat.le_ceil ‖x‖)
    exact absurd h (not_le.mpr (lt_add_one _))
  have h₁ : Tendsto (fun m : ℕ => ν {x : X | ‖x‖ ≤ m + 1}) atTop (𝓝 (ν univ)) := by
    have h := tendsto_measure_iUnion_atTop (μ := ν) (s := fun m : ℕ => {x : X | ‖x‖ ≤ m + 1})
      fun m m' hm x (hx : ‖x‖ ≤ m + 1) => hx.trans
        (add_le_add_left (Nat.cast_le (α := ℝ).mpr hm) 1)
    rwa [hU] at h
  have h₃ : Tendsto (fun m : ℕ => ν {x : X | (m:ℝ) + 1 ≤ ‖x‖}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun m : ℕ => {x : X | (m:ℝ) + 1 ≤ ‖x‖})
      (fun m => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet)
      (fun m m' hm x (hx : (m':ℝ) + 1 ≤ ‖x‖) => (add_le_add_left
        (Nat.cast_le (α := ℝ).mpr hm) 1).trans hx)
      ⟨0,((measure_mono (subset_univ _)).trans_lt hfin.lt_top).ne⟩
    rwa [hI,measure_empty] at h
  have h₄ : ν univ ≤ ENNReal.ofReal c * eLpNorm u 6 μ * 0 ^ (1/2:ℝ) :=
    le_of_tendsto_of_tendsto' h₁ (ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const.tendsto 0).comp h₃)
        (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₆.2.ne))) key
  rw [ENNReal.zero_rpow_of_pos one_half_pos,mul_zero,hν .univ,setLIntegral_univ] at h₄
  have h₅ : L =ᵐ[μ] fun _ => 0 := ((lintegral_eq_zero_iff
    (hLc.measurable.enorm.pow_const _)).mp (le_antisymm h₄ bot_le)).mono fun x hx => by
      have h := (ENNReal.rpow_eq_zero_iff_of_pos two_pos).mp hx
      exact enorm_eq_zero.mp h
  haveI : μ.IsOpenPosMeasure := (hb.open_volume _).2
  have hL0 := (Continuous.ae_eq_iff_eq μ hLc continuous_const).mp h₅
  have hf (x : X) : fderiv ℝ u x = 0 := by
    have h (i : Fin 3) : mvfderiv S₃ u x (F.e x i) = 0 := abs_nonpos_iff.mp
      ((F.component_le hb (mvfderiv S₃ u) i x).trans (congrFun hL0 x).le)
    refine ContinuousLinearMap.ext fun w => ?_
    have hw := LeafHessian.covector_expand F (mvfderiv S₃ u x) w
    simp only [h,mul_zero,Finset.sum_const_zero] at hw
    rw [mvfderiv,mfderiv_eq_fderiv] at hw
    exact hw
  have hu₀ : u = fun _ => u x := funext fun y =>
    is_const_of_fderiv_eq_zero (hu.contDiff.differentiable (by simp)) hf y x
  rw [hu₀] at h₆
  rcases (memLp_const_iff (by norm_num) ENNReal.ofNat_ne_top).mp h₆ with h | h
  · exact h
  · have hv := (Coulomb.volume_comparison hb hΛ hc).2 univ
    rw [measure_univ_of_isAddLeftInvariant,top_le_iff,Measure.smul_apply,smul_eq_mul]
      at hv
    exact absurd hv (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h).ne

end Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b Λ : ℝ}

namespace FramedProduct

/-- On a leaf of a framed product a smooth weak solution with source zero vanishes. -/
theorem leaf_harmonic (P : FramedProduct C a b Λ) (s : P.J) {u : X → ℝ}
    (hu : ContMDiff S₃ ℝ₀ ∞ u) (h : WeakPoisson (C.spatial (P.slab.level s))
      (pairing (C.spatial (P.slab.level s)) fun _ => 0) u) (x : X) : u x = 0 := by
  obtain ⟨h₆,h₂,he⟩ := (weakPoisson_iff _ hu).mp h
  refine harmonic_six _ (spatialFrame C (P.slab.level s)) P.one_le (fun x v => ?_) hu h₆ h₂
    (fun φ hφ hk => (he φ hφ hk).trans (by simp only [zero_mul,integral_zero])) x
  rw [(P.coordinates (P.leaf s x)).2.2 s]
  exact P.comparable s.val s.property x v

/-- Any smooth array `B` of real `4×4` matrices with `B(t) ∈ L⁶`, `dB(t) ∈ L²` and
`-ΔB = curl A` entrywise is a normalized potential. Its lowered entries are skew. -/
theorem exists_potential (P : FramedProduct C a b Λ) {B : Fin 3 → M → Mat}
    (hs : ∀ i α β, SmoothScalar I fun p => B i p α β)
    (hB : ∀ (i : Fin 3) (α β : Fin 4) (s : P.J),
      MemLp (fun x => B i (P.leaf s x) α β) 6 (volumeMeasure (C.spatial (P.slab.level s))) ∧
      MemLp (covectorLength (inducedField S₃ I (P.leaf s) g)
        (mvfderiv S₃ fun x => B i (P.leaf s x) α β)) 2
          (volumeMeasure (C.spatial (P.slab.level s))) ∧
      ∀ x, -C.lap (fun p => B i p α β) (P.leaf s x) = curlA C i (P.leaf s x) α β) :
    ∃ B' : Cartan.Potential I M, B'.B = B ∧ P.slab.Normalized B' := by
  have hw (i : Fin 3) (α β : Fin 4) (s : P.J) : WeakPoisson (C.spatial (P.slab.level s))
      (pairing (C.spatial (P.slab.level s)) fun x => curlA C i (P.leaf s x) α β)
      fun x => B i (P.leaf s x) α β := by
    refine (weakPoisson_pointwise _ (P.slab.leaf_smooth (hs i α β) s)
      (P.slab.leaf_smooth (curlA_smooth C i α β) s).continuous).mpr
        ⟨(hB i α β s).1,(hB i α β s).2.1,fun x => ?_⟩
    rw [← (hB i α β s).2.2 x,laplacian_restrict C (P.slab.level s) (hs i α β)]
  refine ⟨⟨B,hs,fun i p α β => ?_⟩,rfl,hw⟩
  have hx := P.leaf_map p (P.slab.values P.long p)
  set s : P.J := ⟨t p,P.slab.values P.long p⟩
  set x : X := (P.chart.map p).2
  have h := poisson_shift (hw i α β s) (hw i β α s) (sign α * sign β)
  have hz : (fun φ : X → ℝ => pairing (C.spatial (P.slab.level s))
      (fun x => curlA C i (P.leaf s x) α β) φ + sign α * sign β *
        pairing (C.spatial (P.slab.level s)) (fun x => curlA C i (P.leaf s x) β α) φ) =
      pairing (C.spatial (P.slab.level s)) fun _ => 0 := by
    funext φ
    have h₁ (x : X) : curlA C i (P.leaf s x) β α =
        -(sign α * sign β) * curlA C i (P.leaf s x) α β := by
      have h₂ : sign α * curlA C i (P.leaf s x) α β = -(sign β * curlA C i (P.leaf s x) β α) :=
        curlA_skew C i _ α β
      linear_combination sign β * h₂ - curlA C i (P.leaf s x) β α * Connection.sign_mul β
    have ha : sign α * sign β * (sign α * sign β) = 1 := by
      rw [mul_mul_mul_comm,Connection.sign_mul,Connection.sign_mul,one_mul]
    simp only [pairing,h₁,mul_assoc (-(sign α * sign β)),integral_const_mul,zero_mul,integral_zero]
    linear_combination (-∫ x, curlA C i (P.leaf s x) α β * φ x
      ∂volumeMeasure (C.spatial (P.slab.level s))) * ha
  rw [hz] at h
  have hv : B i (P.leaf s x) α β + sign α * sign β * B i (P.leaf s x) β α = 0 :=
    P.leaf_harmonic s ((P.slab.leaf_smooth (hs i α β) s).add
      (contMDiff_const.mul (P.slab.leaf_smooth (hs i β α) s))) h x
  rw [← hx]
  change sign α * B i (P.leaf s x) α β = -(sign β * B i (P.leaf s x) β α)
  linear_combination sign α * hv - sign β * B i (P.leaf s x) β α * Connection.sign_mul α

end FramedProduct

end Curvature.Recovery
