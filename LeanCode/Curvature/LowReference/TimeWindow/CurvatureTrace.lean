import Curvature.Coulomb.Data.CurvatureSource
import Curvature.LowReference.TimeWindow.SectionTrace

/-!
# The curvature flux through one section

For `st:a33-reference-window:fixed-caps`. The norm `‖R(t)‖_{H¹(Σ_t)}` is the square sum of the
frame entries and of the differentials of these scalars on the leaf. The generator has length `√2`
in the observer frame, so `|R·ℓ|² ≤ 2|R|²`. The transverse trace estimate in the chart
`(u, d_ω u)` bounds the flux density of a section by `2C³‖R(t)‖²_{H¹}` when `n ≤ 1`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Angular (Sphere)
open Bel.Phase (Plane)
open Connection (sign)
open DivCurl (arrayNorm arrayNorm_sq)
open Harmonic (X volumeMeasure)
open Optical.Lapse
open Strategy (Slab Phases Sign)

universe u

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

/-- The indices of the curvature entries. -/
abbrev Four := Fin 4 × Fin 4 × Fin 4 × Fin 4

theorem square_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f : α → E)
    (μ : Measure α) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num)
  simpa only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat] using h

theorem sum_square {α ι : Type*} [MeasurableSpace α] [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ a, Measurable (f a)) (μ : Measure α) :
    ∫⁻ z, ∑ a, ‖f a z‖ₑ ^ 2 ∂μ = ∑ a, ∫⁻ z, ‖f a z‖ₑ ^ 2 ∂μ :=
  lintegral_finsetSum _ fun a _ => (hf a).enorm.pow_const 2

theorem enorm_square (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]

/-- The square norm of the length of an array. -/
theorem array_square {α ι : Type*} [MeasurableSpace α] [Fintype ι] {f : ι → α → ℝ} {g : α → ℝ}
    (hf : ∀ a, Measurable (f a)) (hg : ∀ x, g x ^ 2 = ∑ a, f a x ^ 2) (μ : Measure α) :
    eLpNorm g 2 μ ^ 2 = ∑ a, ∫⁻ x, ‖f a x‖ₑ ^ 2 ∂μ := by
  rw [square_norm,← sum_square hf]
  refine lintegral_congr fun x => ?_
  rw [enorm_square,hg,ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun a _ => (enorm_square _).symm

theorem add_square {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) (g : α → ℝ≥0∞)
    (μ : Measure α) :
    ∫⁻ z, (‖f z‖ₑ ^ 2 + g z) ∂μ = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ + ∫⁻ z, g z ∂μ :=
  lintegral_add_left (hf.enorm.pow_const 2) g

theorem two_mul_le_sq (a b : ℝ≥0∞) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  wlog h : a ≤ b generalizing a b
  · have H := this b a (le_of_not_ge h)
    rwa [mul_right_comm,add_comm] at H
  obtain ⟨d,rfl⟩ := exists_add_of_le h
  calc 2 * a * (a + d) ≤ 2 * a * (a + d) + d ^ 2 := le_self_add
    _ = a ^ 2 + (a + d) ^ 2 := by ring

variable {S : Slab.{u}}

section Contraction

variable {σ : ℝ} {w : S.M → ℝ} (h : S.Signed σ w) (p : S.M)

/-- The generator has Euclidean length `√2` in the observer frame. -/
theorem generator_frame : ∃ c : Fin 4 → ℝ, ∑ μ, c μ ^ 2 = 2 ∧
    h.null.L p = ∑ μ, c μ • S.e μ p := by
  let c : Fin 4 → ℝ := fun μ => (S.frame p).repr (h.null.L p) μ
  have he : h.null.L p = ∑ μ, c μ • S.e μ p := ((S.frame p).sum_repr _).symm
  have hg (β : Fin 4) : S.g p (h.null.L p) (S.e β p) = c β * sign β := by
    rw [he,map_sum,_root_.sum_apply]
    simp only [map_smul,smul_apply,S.gram,smul_eq_mul,mul_ite,mul_zero]
    exact Fintype.sum_ite_eq' β _
  have h₀ : c 0 = 1 := by
    have h₁ : S.g p (h.null.L p) (S.e 0 p) = -1 := by
      rw [S.e_zero]
      change S.g p (h.null.T p + h.null.N p) (h.null.T p) = -1
      rw [map_add,add_apply,h.null.T_unit,S.metric.symm p (h.null.N p),h.null.N_perp,add_zero]
    rw [hg,Connection.sign_zero] at h₁
    linarith only [h₁]
  have h₂ : ∑ β, c β ^ 2 * sign β = 0 := by
    rw [← h.null.L_null p]
    conv_rhs => arg 2; rw [he]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul,hg,smul_eq_mul]
    ring
  refine ⟨c,?_,he⟩
  rw [Fin.sum_univ_succ] at h₂ ⊢
  simp only [Connection.sign_zero,Connection.sign_succ,h₀,mul_one] at h₂ ⊢
  linarith only [h₂]

/-- `|R·ℓ|² ≤ 2|R|²`, by the Cauchy--Schwarz inequality in the last slot. -/
theorem contraction_sq : arrayNorm (S.RL p (h.null.L p)) ^ 2 ≤ 2 * S.len S.R p ^ 2 := by
  obtain ⟨c,hc,he⟩ := generator_frame h p
  rw [arrayNorm_sq,S.len_sq,← hc,Fintype.sum_prod_type,
    Fintype.sum_prod_type (f := fun a : Four => _),Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hl : S.RL p (h.null.L p) (a,b,d) = ∑ μ, c μ * S.R (a,b,d,μ) p := by
    rw [he]
    exact (Coulomb.four_linear S.metric.toSmoothMetric p Finset.univ c (fun μ => S.e μ p)
      (S.e a p) (S.e b p) (S.e d p)).2.2.2
  rw [hl]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Contraction

theorem R_smooth (S : Slab.{u}) (a : Four) : SmoothScalar A₄ (S.R a) :=
  Coulomb.four_smooth S.metric.toSmoothMetric S.setting.atlas (S.smooth _) (S.smooth _)
    (S.smooth _) (S.smooth _)

/-- The square of `‖R(t)‖_{H¹(Σ_t)}`: the integrals of the squares of the frame entries and of the
lengths of the differentials of these scalars on the leaf. -/
def curvatureSq (S : Slab.{u}) (t : S.J) : ℝ≥0∞ :=
  ∑ a : Four, ∫⁻ z, (‖S.R a z.val‖ₑ ^ 2 +
    ‖Green.covectorLength (S.h t) (mvfderiv S₃ fun y : S.Leaf t => S.R a y.val) z‖ₑ ^ 2) ∂S.μ t

/-- The norm `‖R(t)‖_{H¹(Σ_t)}`. -/
def curvatureNorm (S : Slab.{u}) (t : S.J) : ℝ≥0∞ := curvatureSq S t ^ (1/2 : ℝ)

theorem curvatureNorm_sq (t : S.J) : curvatureNorm S t ^ 2 = curvatureSq S t := by
  rw [curvatureNorm,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

/-- The square of the slice norm of an array is the sum of the squares over the entries. -/
theorem slice_sq {ι : Type*} [Fintype ι] {U : ι → S.M → ℝ} (hU : ∀ a, Measurable (U a)) (t : S.J) :
    S.slice 2 (S.len U) t ^ 2 = ∑ a, ∫⁻ z : S.Leaf t, ‖U a z.val‖ₑ ^ 2 ∂S.μ t := by
  rw [S.slice_eq]
  exact array_square (f := fun a (z : S.Leaf t) => U a z.val)
    (fun a => (hU a).comp measurable_subtype_coe) (fun z => S.len_sq U z.val) (S.μ t)

/-- The norm of the curvature consists of the slice norms of the array and of its spatial frame
derivatives. -/
theorem curvatureSq_eq (t : S.J) : curvatureSq S t =
    S.slice 2 (S.len S.R) t ^ 2 + S.slice 2 (S.len (S.grad S.R)) t ^ 2 := by
  have hc (a : Four) : Measurable (S.R a) :=
    (Coarea.scalar_contMDiff (R_smooth S a)).continuous.measurable
  have hd (a : Fin 3 × Four) : Measurable (S.grad S.R a) :=
    (Coarea.scalar_contMDiff (S.d_smooth (R_smooth S a.2) a.1.succ)).continuous.measurable
  have h : ∑ a : Fin 3 × Four, ∫⁻ z : S.Leaf t, ‖S.grad S.R a z.val‖ₑ ^ 2 ∂S.μ t =
      ∑ a : Four, ∑ i : Fin 3, ∫⁻ z : S.Leaf t, ‖S.grad S.R (i,a) z.val‖ₑ ^ 2 ∂S.μ t :=
    Fintype.sum_prod_type_right _
  rw [slice_sq hc,slice_sq hd,h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : ∑ i : Fin 3, ∫⁻ z : S.Leaf t, ‖S.grad S.R (i,a) z.val‖ₑ ^ 2 ∂S.μ t =
      ∫⁻ z : S.Leaf t, ∑ i : Fin 3, ‖S.grad S.R (i,a) z.val‖ₑ ^ 2 ∂S.μ t :=
    (sum_square (f := fun i (z : S.Leaf t) => S.grad S.R (i,a) z.val)
      (fun i => (hd (i,a)).comp measurable_subtype_coe) (S.μ t)).symm
  rw [hs]
  refine Eq.trans ?_ (add_square (f := fun z : S.Leaf t => S.R a z.val)
    ((hc a).comp measurable_subtype_coe) _ (S.μ t))
  refine lintegral_congr fun z => congrArg (‖S.R a z.val‖ₑ ^ 2 + ·) ?_
  rw [S.leaf_length (R_smooth S a).mdifferentiable t z,enorm_square,S.len_sq,Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique,enorm_square]
  rfl

section Trace

variable {ι : Type*} [Fintype ι]

/-- The differential of a smooth array along a leaf has the length of its spatial frame
derivatives. -/
theorem derivative_leaf {U : ι → S.M → ℝ} (hU : ∀ a, SmoothScalar A₄ (U a)) (t : S.J)
    (z : S.Leaf t) : derivativeLength (S.riemannian t)
      (fun z => (WithLp.toLp 2 fun a => U a z.val : EuclideanSpace ℝ ι)) z =
        S.len (S.grad U) z.val := by
  let V : S.Leaf t → EuclideanSpace ℝ ι := fun z => WithLp.toLp 2 fun a => U a z.val
  let L := S.maximal.connection_level t
  have hs (a : ι) : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun z : S.Leaf t => U a z.val :=
    (Coarea.scalar_contMDiff (hU a)).comp (S.maximal.slab.smooth t)
  have hV : MDifferentiableAt S₃ 𝓘(ℝ,EuclideanSpace ℝ ι) V z :=
    ((EuclideanSpace.equiv ι ℝ).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr hs)).mdifferentiable (by simp) z
  have hd (a : ι) (i : Fin 3) :
      mvfderiv S₃ V z (S.setting.leafFrame L z i) a = S.grad U (i,a) z.val := by
    let Q : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj a
    have h₁ := mfderiv_comp_apply z (g := Q) (f := V) Q.mdifferentiableAt hV
      (S.setting.leafFrame L z i)
    rw [Q.mfderiv_eq] at h₁
    exact h₁.symm.trans (S.leaf_differential (hU a).mdifferentiable t z i)
  refine (derivativeLength_frame (S.riemannian t) (S.setting.leafFrame L z)
    (S.setting.leafFrame_orthonormal L z)).trans (congrArg Real.sqrt ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact congrArg (· ^ 2) (hd a i)

/-- The transverse trace estimate with all exponents equal to two. -/
theorem square_trace {M E : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S₃ ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : BilinearField S₃ M} (hg : IsRiemannian S₃ g) {C : ℝ} (hK : 1 ≤ C)
    (e : X ≃ₘ^∞⟮S₃,S₃⟯ M) (hc : ∀ x, SpatialCap.Comparable C (inducedField S₃ S₃ e g x)) {f : M → E}
    (hf : ContMDiff S₃ 𝓘(ℝ,E) ∞ f) (h₀ : eLpNorm f 2 (volumeMeasure hg) < ⊤)
    (h₁ : MemLp (derivativeLength hg f) 2 (volumeMeasure hg)) (v : ℝ) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ChartData.area hg e v ≤ 2 * ENNReal.ofReal (C ^ 3) *
      eLpNorm f 2 (volumeMeasure hg) * eLpNorm (derivativeLength hg f) 2 (volumeMeasure hg) := by
  have o₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hx : ENNReal.ofReal ((2-1) * (2/(2-1))) = 2 := by norm_num
  have H := trace_array hg e hK hc (m := 2) (p := 2) le_rfl one_lt_two (hf.of_le (by simp))
    (by rw [hx]; exact ⟨hf.continuous.aestronglyMeasurable,h₀⟩) (by rw [o₂]; exact h₁)
  have H' := (le_iSup (fun v => eLpNorm f (ENNReal.ofReal 2) (ChartData.area hg e v) ^ (2:ℝ))
    v).trans H
  rwa [hx,o₂,show ((2:ℝ)-1) = 1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_two,square_norm,
    ← ENNReal.ofReal_pow (zero_le_one.trans hK)] at H'

theorem array_smooth {U : ι → S.M → ℝ} (hU : ∀ a, SmoothScalar A₄ (U a)) (t : S.J) :
    ContMDiff S₃ 𝓘(ℝ,EuclideanSpace ℝ ι) ∞
      (fun z : S.Leaf t => (WithLp.toLp 2 fun a => U a z.val : EuclideanSpace ℝ ι)) := by
  have hs (a : ι) : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun z : S.Leaf t => U a z.val :=
    (Coarea.scalar_contMDiff (hU a)).comp (S.maximal.slab.smooth t)
  exact (EuclideanSpace.equiv ι ℝ).symm.contDiff.contMDiff.comp (contMDiff_pi_space.mpr hs)

theorem slice_array (U : ι → S.M → ℝ) (t : S.J) :
    eLpNorm (fun z : S.Leaf t => (WithLp.toLp 2 fun a => U a z.val : EuclideanSpace ℝ ι)) 2
      (volumeMeasure (S.riemannian t)) = S.slice 2 (S.len U) t := by
  have hn : (fun z : S.Leaf t => ‖(WithLp.toLp 2 fun a => U a z.val : EuclideanSpace ℝ ι)‖) =
      fun z => S.len U z.val := funext fun z => (DivCurl.arrayNorm_eq _).symm
  rw [← eLpNorm_norm,hn]
  exact (S.slice_eq 2 (S.len U) t).symm

theorem slice_derivative {U : ι → S.M → ℝ} (hU : ∀ a, SmoothScalar A₄ (U a)) (t : S.J) :
    eLpNorm (derivativeLength (S.riemannian t)
      (fun z : S.Leaf t => (WithLp.toLp 2 fun a => U a z.val : EuclideanSpace ℝ ι))) 2
        (volumeMeasure (S.riemannian t)) = S.slice 2 (S.len (S.grad U)) t ∧
    AEStronglyMeasurable (derivativeLength (S.riemannian t)
      (fun z : S.Leaf t => (WithLp.toLp 2 fun a => U a z.val : EuclideanSpace ℝ ι)))
        (volumeMeasure (S.riemannian t)) := by
  have hg (a : Fin 3 × ι) : Continuous (S.grad U a) :=
    (Coarea.scalar_contMDiff (S.d_smooth (hU a.2) a.1.succ)).continuous
  have hl : Continuous (S.len (S.grad U)) := S.len_continuous hg
  have hm : Continuous fun z : S.Leaf t => S.len (S.grad U) z.val := hl.comp continuous_subtype_val
  rw [funext (derivative_leaf hU t)]
  exact ⟨(S.slice_eq 2 (S.len (S.grad U)) t).symm,hm.aestronglyMeasurable⟩

/-- The trace of a smooth array on a coordinate plane, for a chart with comparison C. -/
theorem plane_trace {C : ℝ} (hK : 1 ≤ C) {t : S.J} (e : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf t)
    (hc : ∀ x, SpatialCap.Comparable C (inducedField S₃ S₃ e (S.h t) x)) {U : ι → S.M → ℝ}
    (hU : ∀ a, SmoothScalar A₄ (U a)) (h₀ : S.slice 2 (S.len U) t < ⊤)
    (h₁ : S.slice 2 (S.len (S.grad U)) t < ⊤) (v : ℝ) :
    ∫⁻ z : S.Leaf t, ‖S.len U z.val‖ₑ ^ 2 ∂ChartData.area (S.riemannian t) e v ≤
      2 * ENNReal.ofReal (C ^ 3) * S.slice 2 (S.len U) t * S.slice 2 (S.len (S.grad U)) t := by
  obtain ⟨e₁,hm⟩ := slice_derivative hU t
  have H := square_trace (S.riemannian t) hK e hc (array_smooth hU t)
    ((slice_array U t).trans_lt h₀) ⟨hm,e₁.trans_lt h₁⟩ v
  rw [slice_array U t,e₁] at H
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) H
  refine congrArg (· ^ 2) ?_
  rw [← enorm_norm (WithLp.toLp 2 fun a => U a z.val : EuclideanSpace ℝ ι)]
  exact congrArg (fun x : ℝ => ‖x‖ₑ) (DivCurl.arrayNorm_eq _)

end Trace

/-- The flux density of a section. The constant is `2C³`. -/
theorem section_flux {Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero} {P : Phases S} {C : ℝ}
    (hn : ∀ p, S.n p ≤ 1) (hC : Terminal.ChartComparison (P.inLabels Ψ) C) (t : S.J) (σ : Sign)
    (θ : Sphere) (v : ℝ) :
    ∫⁻ p, ‖arrayNorm (S.RL p ((P.signed σ θ).null.L p))‖ₑ ^ 2 * ENNReal.ofReal (S.n p)
      ∂(P.signed σ θ).sectionArea t v ≤ ENNReal.ofReal (2 * C ^ 3) * curvatureSq S t := by
  have hK := hC.one_le
  have hp : 0 < C ^ 3 := pow_pos (one_pos.trans_le hK) 3
  rcases eq_or_ne (curvatureSq S t) ⊤ with hT | hT
  · rw [hT,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  rw [curvatureSq_eq] at hT ⊢
  have h₀ : S.slice 2 (S.len S.R) t < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => hT ?_
    rw [h,ENNReal.top_pow two_ne_zero,top_add]
  have h₁ : S.slice 2 (S.len (S.grad S.R)) t < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => hT ?_
    rw [h,ENNReal.top_pow two_ne_zero,add_top]
  obtain ⟨e,he,hc⟩ := exists_chart hC t σ θ
  have hR : Continuous (S.len S.R) :=
    S.len_continuous fun a => (Coarea.scalar_contMDiff (R_smooth S a)).continuous
  have hb (p : S.M) : ‖arrayNorm (S.RL p ((P.signed σ θ).null.L p))‖ₑ ^ 2 *
      ENNReal.ofReal (S.n p) ≤ 2 * ‖S.len S.R p‖ₑ ^ 2 := by
    refine (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hn p))).trans ?_
    have h2 : 2 * ENNReal.ofReal (S.len S.R p ^ 2) = ENNReal.ofReal (2 * S.len S.R p ^ 2) := by
      rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    rw [enorm_square,enorm_square,h2]
    exact ENNReal.ofReal_le_ofReal (contraction_sq (P.signed σ θ) p)
  calc _ ≤ ∫⁻ p, 2 * ‖S.len S.R p‖ₑ ^ 2 ∂(P.signed σ θ).sectionArea t v := lintegral_mono hb
    _ = 2 * ∫⁻ z, ‖S.len S.R z.val‖ₑ ^ 2 ∂ChartData.area (S.riemannian t) e v := by
      rw [lintegral_const_mul _ (hR.measurable.enorm.pow_const 2),sectionArea_plane e he]
      exact congrArg (2 * ·) (lintegral_map (hR.measurable.enorm.pow_const 2)
        (S.maximal.slab.smooth t).continuous.measurable)
    _ ≤ 2 * (2 * ENNReal.ofReal (C ^ 3) * S.slice 2 (S.len S.R) t *
        S.slice 2 (S.len (S.grad S.R)) t) :=
      mul_le_mul_right (plane_trace hK e hc (R_smooth S) h₀ h₁ v) 2
    _ = ENNReal.ofReal (2 * C ^ 3) * (2 * S.slice 2 (S.len S.R) t *
        S.slice 2 (S.len (S.grad S.R)) t) := by
      rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
      ring
    _ ≤ _ := mul_le_mul_right (two_mul_le_sq _ _) _

end Curvature.LowReference.TimeWindow
