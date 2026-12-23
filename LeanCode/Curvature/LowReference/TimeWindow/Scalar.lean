import Curvature.LowReference.TimeWindow.Between
import Curvature.LowReference.TimeWindow.Flux
import Curvature.Strategy.Restrict.Tests

/-!
# The scalar constant on prefixes

For `st:a33-reference-window:fixed-caps`. The quantity `Φ₈^ref(s)` is the least constant in the
estimate of `‖A∂φ‖` on `t⁻¹([0,s])` by `𝔉_s(φ) + 𝔈_s(φ)`, with the value zero at `s = 0`. The
restriction of a test to a shorter prefix decreases both norms. On a strip `{q < t ≤ r}` the square
of `‖A∂φ‖` is at most `(r-q) a_∞² 𝔈_r(φ)²`. So `Φ₈^ref(r)² ≤ Φ₈^ref(q)² + (r-q) a_∞²`, and the same
increment bounds the square of the running supremum.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Angular (Sphere)
open DivCurl (arrayNorm)
open Harmonic (X)
open Strategy (Slab Phases Sign)

universe u

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

local notation "A₄" => 𝓡∂ 4

variable {S : Slab.{u}}

/-- The length of the contraction `A_j ∂^j φ` is at most the product of the lengths. -/
theorem transport_le (S : Slab.{u}) (φ : S.M → ℝ) (p : S.M) :
    S.len (S.transportScalar φ) p ≤ S.len S.A p * S.len (S.grad fun _ : Unit => φ) p := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (S.len_nonneg _ _) (S.len_nonneg _ _))
  rw [mul_pow,S.len_sq,S.len_sq,S.len_sq,Fintype.sum_prod_type,Fintype.sum_prod_type_right
    (f := fun a => S.A a p ^ 2),Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Fintype.sum_unique,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => S.A (j,a) p)
    fun j => S.d j.succ φ p

section Prefix

variable {r : ℝ} (h₀ : 0 < r) (hr : r ≤ S.τ) {φ : (S.restrict h₀ hr).M → ℝ}

theorem extend_comp (f : (S.restrict h₀ hr).M → ℝ) : S.extend h₀ hr f ∘ S.inc h₀ hr = f :=
  funext (S.extend_inc h₀ hr f)

theorem extend_measurable {f : (S.restrict h₀ hr).M → ℝ} (hf : Continuous f) :
    Measurable (S.extend h₀ hr f) :=
  (S.inc_embedding h₀ hr).measurableEmbedding.measurable_extend hf.measurable measurable_const

/-- The length of `A∂φ` on a prefix. -/
abbrev transportLength (φ : (S.restrict h₀ hr).M → ℝ) : (S.restrict h₀ hr).M → ℝ :=
  (S.restrict h₀ hr).len ((S.restrict h₀ hr).transportScalar φ)

/-- The length of the spatial derivatives of a function on a prefix. -/
abbrev gradLength (φ : (S.restrict h₀ hr).M → ℝ) : (S.restrict h₀ hr).M → ℝ :=
  (S.restrict h₀ hr).len ((S.restrict h₀ hr).grad fun _ : Unit => φ)

theorem gradLength_continuous (hφ : SmoothScalar A₄ φ) : Continuous (gradLength h₀ hr φ) :=
  (S.restrict h₀ hr).len_continuous fun a =>
    (Coarea.scalar_contMDiff (Slab.grad_smooth (fun _ => hφ) a)).continuous

theorem transportLength_continuous (hφ : SmoothScalar A₄ φ) :
    Continuous (transportLength h₀ hr φ) :=
  (S.restrict h₀ hr).len_continuous fun a => (Coarea.scalar_contMDiff
    (Slab.contract_smooth (Slab.grad_smooth fun _ => hφ) a)).continuous

theorem extend_transport (φ : (S.restrict h₀ hr).M → ℝ) (p : S.M) :
    ‖S.extend h₀ hr (transportLength h₀ hr φ) p‖ₑ ≤
      S.sup (S.len S.A) * ‖S.extend h₀ hr (gradLength h₀ hr φ) p‖ₑ := by
  by_cases hp : ∃ y, S.inc h₀ hr y = p
  · obtain ⟨y,rfl⟩ := hp
    rw [S.extend_inc,S.extend_inc]
    have hA : (S.restrict h₀ hr).len (S.restrict h₀ hr).A y = S.len S.A (S.inc h₀ hr y) :=
      congrArg arrayNorm (funext fun a => congrFun (S.restrict_A h₀ hr a) y)
    have h := transport_le (S.restrict h₀ hr) φ y
    rw [hA] at h
    rw [Real.enorm_eq_ofReal ((S.restrict h₀ hr).len_nonneg _ _)]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [← Real.enorm_eq_ofReal (mul_nonneg (S.len_nonneg _ _) ((S.restrict h₀ hr).len_nonneg _ _)),
      enorm_mul]
    exact mul_le_mul_left (le_iSup (fun p => ‖S.len S.A p‖ₑ) _) _
  · have hz (f : (S.restrict h₀ hr).M → ℝ) : S.extend h₀ hr f p = 0 :=
      Function.extend_apply' _ _ _ hp
    rw [hz,hz,enorm_zero,mul_zero]

/-- The strip bound: on `{q < t ≤ r}` the square of the norm of `A∂φ` is at most
`(r-q) a_∞² 𝔈_r(φ)²`. -/
theorem strip_bound (hn : ∀ p, S.n p ≤ 1) (P : Phases S) (hφ : SmoothScalar A₄ φ) {q : ℝ}
    (hq : 0 ≤ q) (hqr : q ≤ r) :
    S.total r (S.extend h₀ hr (transportLength h₀ hr φ)) ^ 2 ≤
      S.total q (S.extend h₀ hr (transportLength h₀ hr φ)) ^ 2 +
        ENNReal.ofReal (r - q) * (S.sup (S.len S.A) ^ 2 * P.sliceEnergy h₀ hr φ ^ 2) := by
  let w := S.extend h₀ hr (transportLength h₀ hr φ)
  let g := S.extend h₀ hr (gradLength h₀ hr φ)
  have hw : Measurable w := extend_measurable h₀ hr (transportLength_continuous h₀ hr hφ)
  let I : ℝ → ℝ≥0∞ := fun u => ∫⁻ z, ‖w (S.X (u,z))‖ₑ ^ 2 *
    ENNReal.ofReal (S.n (S.X (u,z))) ∂S.μ S.zero
  have hsub : Icc 0 r ⊆ Icc 0 q ∪ Ioc q r := fun u hu =>
    (le_or_gt u q).imp (fun h => ⟨hu.1,h⟩) fun h => ⟨h,hu.2⟩
  have hI (u : ℝ) (hu : u ∈ Ioc q r) : I u ≤ S.sup (S.len S.A) ^ 2 * P.sliceEnergy h₀ hr φ ^ 2 := by
    have hu' : u ∈ Icc 0 r := ⟨hq.trans hu.1.le,hu.2⟩
    have he : S.slice 2 g u ≤ P.sliceEnergy h₀ hr φ := by
      rw [← S.restrict_slice h₀ hr 2 g hu',extend_comp]
      exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 r) => (S.restrict h₀ hr).slice 2
        (gradLength h₀ hr φ) t) u hu'
    calc I u ≤ ∫⁻ z, S.sup (S.len S.A) ^ 2 * ‖g (S.X (u,z))‖ₑ ^ 2 ∂S.μ S.zero := by
          refine lintegral_mono fun z => ?_
          refine (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hn _))).trans ?_
          rw [← mul_pow]
          exact pow_le_pow_left' (extend_transport h₀ hr φ _) 2
      _ ≤ S.sup (S.len S.A) ^ 2 * ∫⁻ z, ‖g (S.X (u,z))‖ₑ ^ 2 ∂S.μ S.zero := by
          refine (lintegral_const_mul'' _ ?_).le
          have hg : Measurable g := extend_measurable h₀ hr (gradLength_continuous h₀ hr hφ)
          have hX : Continuous fun z : S.Leaf S.zero => S.X (u,z) :=
            continuous_subtype_val.comp (S.flow ⟨u,hu'.1,hu'.2.trans hr⟩).continuous
          exact ((hg.comp hX.measurable).enorm.pow_const 2).aemeasurable
      _ = S.sup (S.len S.A) ^ 2 * S.slice 2 g u ^ 2 :=
          congrArg (S.sup (S.len S.A) ^ 2 * ·) (square_norm _ _).symm
      _ ≤ _ := mul_le_mul_right (pow_le_pow_left' he 2) _
  rw [S.total_sq hw hr,S.total_sq hw (hqr.trans hr)]
  calc ∫⁻ u in Icc 0 r, I u ≤ (∫⁻ u in Icc 0 q, I u) + ∫⁻ u in Ioc q r, I u :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ (∫⁻ u in Icc 0 q, I u) + ∫⁻ _ in Ioc q r,
          S.sup (S.len S.A) ^ 2 * P.sliceEnergy h₀ hr φ ^ 2 :=
        add_le_add le_rfl (setLIntegral_mono measurable_const hI)
    _ = _ := by rw [setLIntegral_const,Real.volume_Ioc,mul_comm (ENNReal.ofReal _)]

end Prefix

section Restriction

variable {q r : ℝ} (h₀ : 0 < q) (hqr : q ≤ r) (hr : r ≤ S.τ)
    {φ : (S.restrict (h₀.trans_le hqr) hr).M → ℝ}

theorem extend_between (f : (S.restrict (h₀.trans_le hqr) hr).M → ℝ) :
    S.extend (h₀.trans_le hqr) hr f ∘ S.inc h₀ (hqr.trans hr) = f ∘ between S h₀ hqr hr :=
  funext fun p => S.extend_inc (h₀.trans_le hqr) hr f (between S h₀ hqr hr p)

/-- Restriction of a test to a shorter prefix does not increase the face norm. -/
theorem angular_restrict (P : Phases S) (hφ : SmoothScalar A₄ φ) :
    (P.fixed q h₀ (hqr.trans hr)).angular (φ ∘ between S h₀ hqr hr) ≤
      (P.fixed r (h₀.trans_le hqr) hr).angular φ := by
  refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => iSup₂_le fun b hb => ?_
  have hb' : b ∈ Ico 0 q := hb
  let F := S.extend (h₀.trans_le hqr) hr
    (((P.signed σ θ).restrict (h₀.trans_le hqr) hr).null.angularLength φ)
  have h₁ : ((P.signed σ θ).restrict h₀ (hqr.trans hr)).null.angularLength
      (φ ∘ between S h₀ hqr hr) = F ∘ S.inc h₀ (hqr.trans hr) :=
    (funext (between_angular h₀ hqr hr P σ θ hφ)).trans (extend_between h₀ hqr hr
      (((P.signed σ θ).restrict (h₀.trans_le hqr) hr).null.angularLength φ)).symm
  have h₂ := face_norm h₀ (hqr.trans hr) (P.signed σ θ) v hb'.1 F
  have h₃ := face_norm (h₀.trans_le hqr) hr (P.signed σ θ) v hb'.1 F
  rw [extend_comp] at h₃
  refine (congrArg (fun G => eLpNorm G 2 _) h₁).trans_le (h₂.trans_le ?_)
  have hi : {p | S.t p ∈ Icc b q} ⊆ {p | S.t p ∈ Icc b r} := fun p hp => ⟨hp.1,hp.2.trans hqr⟩
  refine (eLpNorm_mono_measure F (Measure.restrict_mono hi le_rfl)).trans ?_
  rw [← h₃]
  exact le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le v
    (le_iSup₂_of_le b ⟨hb'.1,hb'.2.trans_le hqr⟩ le_rfl)))

theorem gradLength_between (hφ : SmoothScalar A₄ φ) :
    gradLength h₀ (hqr.trans hr) (φ ∘ between S h₀ hqr hr) =
      S.extend (h₀.trans_le hqr) hr (gradLength (h₀.trans_le hqr) hr φ) ∘
        S.inc h₀ (hqr.trans hr) := by
  rw [extend_between h₀ hqr hr]
  exact funext fun p => congrArg arrayNorm (funext fun a => between_d h₀ hqr hr hφ a.1.succ p)

theorem transportLength_between (hφ : SmoothScalar A₄ φ) :
    transportLength h₀ (hqr.trans hr) (φ ∘ between S h₀ hqr hr) =
      S.extend (h₀.trans_le hqr) hr (transportLength (h₀.trans_le hqr) hr φ) ∘
        S.inc h₀ (hqr.trans hr) := by
  rw [extend_between h₀ hqr hr]
  exact funext fun p => congrArg arrayNorm (funext fun a => between_transport h₀ hqr hr hφ a p)

/-- Restriction of a test to a shorter prefix does not increase the slice norm. -/
theorem energy_restrict (P : Phases S) (hφ : SmoothScalar A₄ φ) :
    P.sliceEnergy h₀ (hqr.trans hr) (φ ∘ between S h₀ hqr hr) ≤
      P.sliceEnergy (h₀.trans_le hqr) hr φ := by
  refine iSup₂_le fun t ht => ?_
  have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hqr⟩
  have h₁ := S.restrict_slice h₀ (hqr.trans hr) 2
    (S.extend (h₀.trans_le hqr) hr (gradLength (h₀.trans_le hqr) hr φ)) ht
  have h₂ := S.restrict_slice (h₀.trans_le hqr) hr 2
    (S.extend (h₀.trans_le hqr) hr (gradLength (h₀.trans_le hqr) hr φ)) ht'
  rw [← gradLength_between h₀ hqr hr hφ] at h₁
  rw [extend_comp] at h₂
  exact (h₁.trans h₂.symm).trans_le (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 r) =>
    (S.restrict (h₀.trans_le hqr) hr).slice 2 (gradLength (h₀.trans_le hqr) hr φ) t) t ht')

end Restriction

/-- The size `D_s(φ) = 𝔉_s(φ) + 𝔈_s(φ)` of a function on a prefix. -/
def size (P : Phases S) {r : ℝ} (h₀ : 0 < r) (hr : r ≤ S.τ) (φ : (S.restrict h₀ hr).M → ℝ) :
    ℝ≥0∞ := (P.fixed r h₀ hr).angular φ + (P.fixed r h₀ hr).energy φ

theorem size_restrict (P : Phases S) {q r : ℝ} (h₀ : 0 < q) (hqr : q ≤ r) (hr : r ≤ S.τ)
    {φ : (S.restrict (h₀.trans_le hqr) hr).M → ℝ} (hφ : SmoothScalar A₄ φ) :
    size P h₀ (hqr.trans hr) (φ ∘ between S h₀ hqr hr) ≤ size P (h₀.trans_le hqr) hr φ :=
  add_le_add (angular_restrict h₀ hqr hr P hφ) (energy_restrict h₀ hqr hr P hφ)

open Classical in
/-- `Φ₈^ref(s)`: the least constant in the estimate of `‖A∂φ‖` on `t⁻¹([0,s])` by `𝔉_s(φ) + 𝔈_s(φ)`,
which is the quantity (B8') of the fixed-phase convention, and zero at `s = 0`. -/
def scalar (P : Phases S) (s : ℝ) : ℝ≥0∞ :=
  if h : 0 < s ∧ s ≤ S.τ then S.Φ P.fixed .b8' h.1 h.2 else 0

theorem scalar_eq (P : Phases S) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) :
    scalar P s = S.Φ P.fixed .b8' h₀ hs := dif_pos ⟨h₀,hs⟩

theorem scalar_zero (P : Phases S) : scalar P 0 = 0 := dif_neg fun h => h.1.false

/-- The infimum of the finite constants, with the norms `𝔉_s` and `𝔈_s` of the setting. -/
theorem scalar_infimum (P : Phases S) (hS : S.τ ≤ 1) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) :
    scalar P s = ⨅ (c : ℝ≥0) (_ : ∀ φ, SmoothScalar A₄ φ →
      P.sliceFlux hS h₀ hs φ + P.sliceEnergy h₀ hs φ < ⊤ →
        eLpNorm (transportLength h₀ hs φ) 2 (S.restrict h₀ hs).dM ≤
          c * (P.sliceFlux hS h₀ hs φ + P.sliceEnergy h₀ hs φ)), (c : ℝ≥0∞) := by
  rw [scalar_eq P h₀ hs]
  refine iInf_congr fun c => iInf_congr_Prop (forall_congr' fun φ => ?_) fun _ => rfl
  rw [P.sliceFlux_eq hS h₀ hs]
  rfl

/-- The infimum is admissible, also for a vanishing size. -/
theorem scalar_admissible (P : Phases S) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)
    (h : scalar P s < ⊤) {φ : (S.restrict h₀ hs).M → ℝ} (hφ : SmoothScalar A₄ φ)
    (hN : size P h₀ hs φ < ⊤) :
    eLpNorm (transportLength h₀ hs φ) 2 (S.restrict h₀ hs).dM ≤
      scalar P s * size P h₀ hs φ := by
  rw [scalar_eq P h₀ hs] at h ⊢
  exact Slab.scalarConstant_admissible h hφ hN

/-- A constant which is admissible in the squared estimates bounds the scalar quantity. -/
theorem scalar_sq_le (P : Phases S) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) {b : ℝ≥0∞} (hb : b < ⊤)
    (h : ∀ φ : (S.restrict h₀ hs).M → ℝ, SmoothScalar A₄ φ → size P h₀ hs φ < ⊤ →
      eLpNorm (transportLength h₀ hs φ) 2 (S.restrict h₀ hs).dM ^ 2 ≤
        b * size P h₀ hs φ ^ 2) : scalar P s ^ 2 ≤ b := by
  refine root_le.mp ?_
  have hc : b ^ (1/2 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.ne
  have he : (b ^ (1/2 : ℝ)) ^ 2 = b := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  rw [scalar_eq P h₀ hs,← ENNReal.coe_toNNReal hc.ne]
  refine Slab.scalarConstant_le.mpr fun φ hφ hN => ?_
  rw [ENNReal.coe_toNNReal hc.ne]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ((h φ hφ hN).trans_eq ?_)
  rw [mul_pow,he]
  rfl

/-- **The increment of the scalar constant**: `c_r² ≤ c_q² + (r-q) a_∞²` for `0 ≤ q ≤ r ≤ S`. -/
theorem scalar_increment (hn : ∀ p, S.n p ≤ 1) (P : Phases S) (hA : S.sup (S.len S.A) < ⊤)
    {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ S.τ) :
    scalar P r ^ 2 ≤ scalar P q ^ 2 + ENNReal.ofReal (r - q) * S.sup (S.len S.A) ^ 2 := by
  have hE {r : ℝ} (h₀ : 0 < r) (hr : r ≤ S.τ) (φ : (S.restrict h₀ hr).M → ℝ) :
      P.sliceEnergy h₀ hr φ ≤ size P h₀ hr φ := le_add_self
  have first {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ S.τ) :
      scalar P r ^ 2 ≤ ENNReal.ofReal r * S.sup (S.len S.A) ^ 2 := by
    rcases hr₀.eq_or_lt with rfl | h₀
    · rw [scalar_zero,zero_pow two_ne_zero]
      exact zero_le
    refine scalar_sq_le P h₀ hr (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top hA)) fun φ hφ _ => ?_
    have hs := strip_bound h₀ hr hn P hφ le_rfl h₀.le
    have hz : S.total 0 (S.extend h₀ hr (transportLength h₀ hr φ)) = 0 := by
      have hm : S.dM (S.cut 0) = 0 := measure_mono_null
        (fun p hp => Or.inl (hp.2.antisymm hp.1)) S.caps_null
      rw [Slab.total,Measure.restrict_eq_zero.mpr hm,eLpNorm_measure_zero]
    rw [hz,zero_pow two_ne_zero,zero_add,sub_zero,← total_prefix S h₀ hr,extend_comp] at hs
    refine hs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' (hE h₀ hr φ) 2) _) _
  rcases hq.eq_or_lt with rfl | h₀
  · rw [scalar_zero,zero_pow two_ne_zero,zero_add,sub_zero]
    exact first hqr hr
  have hf : scalar P q ^ 2 < ⊤ := (first hq (hqr.trans hr)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hA))
  have hf' : scalar P q < ⊤ := by
    by_contra h
    rw [not_lt_top_iff.mp h] at hf
    exact absurd hf (by simp)
  refine scalar_sq_le P (h₀.trans_le hqr) hr (ENNReal.add_lt_top.mpr ⟨hf,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hA)⟩) fun φ hφ hN => ?_
  have hs := strip_bound (h₀.trans_le hqr) hr hn P hφ hq hqr
  have hr' := size_restrict P h₀ hqr hr hφ
  have ha := scalar_admissible P h₀ (hqr.trans hr) hf' (between_scalar h₀ hqr hr hφ)
    (hr'.trans_lt hN)
  rw [transportLength_between h₀ hqr hr hφ,total_prefix] at ha
  rw [← total_prefix S (h₀.trans_le hqr) hr,extend_comp] at hs
  refine hs.trans ?_
  rw [add_mul,mul_assoc]
  refine add_le_add ?_ (mul_le_mul_right (mul_le_mul_right
    (pow_le_pow_left' (hE (h₀.trans_le hqr) hr φ) 2) _) _)
  rw [← mul_pow]
  exact pow_le_pow_left' (ha.trans (mul_le_mul_right hr' _)) 2

/-- `R₈(s)`: the running supremum of `Φ₈^ref`. -/
def scalarSup (P : Phases S) (s : ℝ) : ℝ≥0∞ := ⨆ r ∈ Icc 0 s, scalar P r

theorem scalarSup_zero (P : Phases S) : scalarSup P 0 = 0 := by
  refine le_antisymm (iSup₂_le fun r hr => ?_) zero_le
  rw [le_antisymm hr.2 hr.1,scalar_zero]

theorem scalarSup_mono (P : Phases S) : Monotone (scalarSup P) := fun _ _ h =>
  biSup_mono fun _ hr => ⟨hr.1,hr.2.trans h⟩

/-- The increment of the square of the running supremum. -/
theorem scalarSup_increment (hn : ∀ p, S.n p ≤ 1) (P : Phases S) (hA : S.sup (S.len S.A) < ⊤)
    {q s : ℝ} (hq : 0 ≤ q) (hs : s ≤ S.τ) :
    scalarSup P s ^ 2 ≤ scalarSup P q ^ 2 + ENNReal.ofReal (s - q) * S.sup (S.len S.A) ^ 2 := by
  refine root_le.mp (iSup₂_le fun r hr => root_le.mpr ?_)
  rcases le_total r q with h | h
  · exact (pow_le_pow_left' (le_iSup₂ (f := fun r (_ : r ∈ Icc 0 q) => scalar P r) r ⟨hr.1,h⟩)
      2).trans le_self_add
  · refine (scalar_increment hn P hA hq h (hr.2.trans hs)).trans (add_le_add ?_ ?_)
    · exact pow_le_pow_left' (le_iSup₂ (f := fun r (_ : r ∈ Icc 0 q) => scalar P r) q
        ⟨hq,le_rfl⟩) 2
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_sub_right hr.2 q)) _

end Curvature.LowReference.TimeWindow
