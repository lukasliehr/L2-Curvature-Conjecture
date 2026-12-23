import Curvature.Optical.Alignment.Residual.Ray
import Curvature.Optical.ParallelFrame.RaySup.Two

/-!
# The residual on a ray patch

Lemma `st:fd115-3:residual`. For each sign there is a constant matrix `O ∈ O(3)`, chosen before
the face, the direction and the patch, such that the cut residual `ϑ_m(g(d_ωN[v],E_i) - (Ov)_i)`,
`m ≤ 3`, has norm at most `C(√η + η)` in `L²_yL^∞_t`. On the first slice this is the initial
rotation and the area of the support. For `S > 0` the model is constant on each ray. The
derivative along the ray is bounded in `L²_y` at every time by the row of `𝐃W` and the connection
arrays, and it is integrated in time.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Matrix Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant radius)
open Optical.NormalData (Event Sign)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-- The derivative of a smooth function of the closed strip along a ray. -/
theorem ray_deriv {f : ℝ × R₂ → ℝ} (hf : ContDiffOn ℝ ∞ f 𝓧) {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    HasDerivWithinAt (fun r => f (r,y)) (slabRate S f (t,y)) (Icc 0 S) t := by
  have hl : HasDerivWithinAt (fun r : ℝ => ((r,y) : ℝ × R₂)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  have h := ((hf (t,y) ⟨ht,mem_univ y⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact h.comp_hasDerivWithinAt t hl (time_line y)

theorem ray_square {f : ℝ × R₂ → ℝ} (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f 𝓧) {z : ℝ × R₂}
    (hz : z ∈ 𝓧) : RaySup.dt S (fun q => |f q| ^ 2) z = 2 * f z * slabRate S f z := by
  have h := ((ray_deriv hf hz.1 z.2).pow 2).derivWithin (uniqueDiffOn_Icc hS _ hz.1)
  simp only [RaySup.dt,sq_abs]
  refine h.trans ?_
  simp

theorem ray_control {f : ℝ × R₂ → ℝ} (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f 𝓧) :
    RaySup.TimeControl S (fun z => |f z|) fun z => |slabRate S f z| where
  duration := hS
  length := fun _ _ => abs_nonneg _
  speed := fun _ _ => abs_nonneg _
  continuous := hf.continuousOn.abs
  derivative := (slabRate_continuous hS hf).abs
  smooth := by
    simp only [sq_abs]
    exact (hf.pow 2).of_le (by simp)
  metric := fun z hz => by rw [ray_square hS hf hz,abs_mul,abs_mul,abs_two]

theorem ray_maximum (f : ℝ × R₂ → ℝ) (y : R₂) :
    RaySup.maximum S (fun z => |f z|) y = ⨆ t ∈ Icc 0 S, ‖f (t,y)‖ₑ := by
  simp only [RaySup.maximum,Real.enorm_abs]

/-- The time maximum of a smooth function on the closed strip. -/
theorem ray_sup_two {f : ℝ × R₂ → ℝ} (hS : 0 < S) (hS₁ : S ≤ 1) (hf : ContDiffOn ℝ ∞ f 𝓧) :
    eLpNorm (fun y => ⨆ t ∈ Icc 0 S, ‖f (t,y)‖ₑ) 2 volume ≤
      eLpNorm (fun y => f (0,y)) 2 volume + eLpNorm (slabRate S f) 2 (Sharp.slab S) := by
  have H := ray_control hS hf
  have h₁ : eLpNorm (RaySup.initial fun z => |f z|) 2 volume ≤
      eLpNorm (fun y => f (0,y)) 2 volume := (eLpNorm_norm fun y => f (0,y)).le
  have h₂ : (ENNReal.ofReal S)^(1/2:ℝ) * eLpNorm (fun z => |slabRate S f z|) 2 (Sharp.slab S) ≤
      eLpNorm (slabRate S f) 2 (Sharp.slab S) :=
    (mul_le_of_le_one_left zero_le (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr hS₁)
      (by norm_num))).trans (eLpNorm_norm (slabRate S f)).le
  have h₃ : eLpNorm (fun y => ⨆ t ∈ Icc 0 S, ‖f (t,y)‖ₑ) 2 volume =
      Sharp.xt S 2 ⊤ fun z => |f z| := by
    rw [RaySup.xt_eq hS H.continuous,funext (ray_maximum (S := S) f)]
  exact h₃.trans_le (H.two.trans (add_le_add h₁ h₂))

/-- A bounded function with support of finite area. -/
theorem support_two {f : R₂ → ℝ} {A : Set R₂} {M G : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hs : Function.support f ⊆ A) (hA : volume A ≤ ENNReal.ofReal G) (h : ∀ y, |f y| ≤ M) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (M*√G) := by
  rw [← eLpNorm_restrict_eq_of_support_subset hs]
  refine (eLpNorm_le_of_ae_bound (C := M) (.of_forall h)).trans ?_
  rw [Measure.restrict_apply_univ,mul_comm,ENNReal.ofReal_mul hM,Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg hG (by norm_num),ENNReal.toReal_ofNat,one_div]
  gcongr

/-- The cost of the derivative of the residual along the rays. -/
def rateCost (K Λ : ℝ) : ℝ :=
  √2*K + K*(arrayConstant K Λ + traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K))

/-- The constant of the residual. -/
def residualCost (K Λ : ℝ) : ℝ := |initialCost K Λ| * √(graphConstant K Λ) + rateCost K Λ

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) (m : ℕ) (O : Matrix (Fin 3) (Fin 3) ℝ) (v : planeAt θ) (i : Fin 3)

/-- The cut residual `ϑ_mF_i` on the face, in the graph labels. -/
def cutResidual (z : ℝ × R₂) : ℝ :=
  D.cutoff σ θ c x₀ m z.2 * D.residual σ θ O v i ((D.chart σ θ).face c z)

/-- The matrix O is a rotation for the sign σ with constant M: it is orthogonal, and all cut
residuals have norm at most `M(√η + η)` in `L²_yL^∞_t`. The fields are continuous on the closed
face, so the essential supremum on a ray is the supremum. -/
def Rotation (M : ℝ) : Prop := O ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
  ∀ (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ x₀ : Space, ∀ m ≤ 3, ∀ i : Fin 3,
    eLpNorm (fun y => ⨆ t ∈ Icc 0 S, ‖D.cutResidual σ θ c x₀ m O v i (t,y)‖ₑ) 2 volume ≤
      ENNReal.ofReal (M*(√η+η))

theorem cutResidual_smooth : ContDiffOn ℝ ∞ (D.cutResidual σ θ c x₀ m O v i) 𝓧 :=
  (((D.graph_cutoffs_face σ θ c x₀).smooth m).comp
    (contDiff_snd (E := ℝ) (F := R₂))).contDiffOn.mul
      (section_smooth (D.chart σ θ) c (D.residual_smooth σ θ v O i))

/-- The model is constant on each ray, and the cutoff does not depend on time. -/
theorem cutResidual_rate {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    slabRate S (D.cutResidual σ θ c x₀ m O v i) (t,y) =
      D.cutoff σ θ c x₀ m y * D.rayRate σ θ v i ((D.chart σ θ).face c (t,y)) := by
  have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ y⟩
  have hl : HasDerivWithinAt (fun r : ℝ => ((r,y) : ℝ × R₂)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  have h₁ := ray_deriv (D.cutResidual_smooth σ θ c x₀ m O v i) ht y
  have h₂ : HasDerivWithinAt (fun r => (D.chart σ θ).face c (r,y))
      (D.T.slab.n ((D.chart σ θ).face c (t,y)) •
        (D.T.phase σ).L ((D.chart σ θ).face c (t,y)) θ) (Icc 0 S) t := by
    rw [← face_tangent_time (D.chart σ θ) c hz]
    exact ((face_smooth (D.chart σ θ) c (t,y) hz).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t hl (time_line y)
  have hd := ((D.comp_smooth σ θ v i ((D.chart σ θ).face c (t,y))
    ⟨ht,mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun r => (D.chart σ θ).face c (r,y)) (Icc 0 S) (Lapse.slab S) :=
    fun r hr => ⟨hr,mem_univ _⟩
  have h₃ := hd.comp_hasDerivWithinAt t h₂ hm
  have h₄ : HasDerivWithinAt (fun r => D.cutoff σ θ c x₀ m y *
      (D.comp σ θ v i ((D.chart σ θ).face c (r,y)) - (O *ᵥ v.val.ofLp) i))
        (D.cutoff σ θ c x₀ m y * D.rayRate σ θ v i ((D.chart σ θ).face c (t,y))) (Icc 0 S) t :=
    (h₃.sub_const _).const_mul _
  exact (uniqueDiffOn_Icc D.T.pos t ht).eq_deriv _ h₁ h₄

/-- The initial term costs `√η` and the area of the support. -/
theorem cutResidual_initial {M₀ : ℝ} (hM : 0 ≤ M₀) (hm : m ≤ 3)
    (h : ∀ x : Space, |D.residual σ θ O v i (0,x)| ≤ M₀) :
    eLpNorm (fun y => D.cutResidual σ θ c x₀ m O v i (0,y)) 2 volume ≤
      ENNReal.ofReal (M₀*√(graphConstant K Λ)) := by
  obtain ⟨hG,h₁,-,hA⟩ := D.cutoff_bounds σ θ c x₀ m hm
  have hs : Function.support (fun y => D.cutResidual σ θ c x₀ m O v i (0,y)) ⊆
      tsupport (D.cutoff σ θ c x₀ m) := fun y hy => by
    by_contra h
    refine hy ?_
    change D.cutoff σ θ c x₀ m y * _ = 0
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
  refine support_two hM hG hs hA fun y => ?_
  rw [cutResidual,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h₁ y)).trans (h _)

/-- The temporal array on the support of a cutoff, in `L²(dy)` at every time. -/
theorem temporal_slice (hm : m ≤ 3) {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => D.cutoff σ θ c x₀ m y *
      √(∑ I, temporalArray D.toFields I ((D.chart σ θ).face c (t,y)) ^ 2)) 2 volume ≤
        ENNReal.ofReal (arrayConstant K Λ * η) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hl := (zero_le_one.trans (one_le_localCost D.one D.one_ratio))
  obtain ⟨-,-,h⟩ := D.slab_local_trace (σ := σ) (θ := θ) (c := c) x₀
    (U := temporalArray D.toFields) (fun I => D.conn_smooth 0 I.1.succ I.2.succ)
      ENNReal.ofReal_lt_top ht (D.temporal t ht)
  have he : ENNReal.ofReal (traceCost (Fin 3 × Fin 3) (K^5)) * (ENNReal.ofReal (localCost K Λ) *
      ENNReal.ofReal (2*K*η)) = ENNReal.ofReal (arrayConstant K Λ * η) := by
    rw [← ENNReal.ofReal_mul hl,← ENNReal.ofReal_mul (traceCost_nonneg _ (by positivity)),
      arrayConstant]
    congr 1
    ring
  rw [he] at h
  refine (eLpNorm_mono fun y => ?_).trans h
  have H := D.transported_face σ θ c |>.2.2.2.2.2.2 x₀
  rw [EuclideanSpace.norm_eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hy : y ∈ tsupport (D.cutoff σ θ c x₀ m)
  · have h₁ : D.ambient x₀ (D.X σ θ c t y) = 1 := by
      refine H.2.core _ ((H.1.support m y hy t ht).trans ?_)
      have := (AngularCutoff.Translated.radii (Λ := Λ) D.one).1 (Nat.succ_le_succ hm)
      linarith
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      ((D.cutoff_bounds σ θ c x₀ m hm).2.1 y)).trans (le_of_eq ?_)
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
    change _ = ‖D.ambient x₀ (D.X σ θ c t y) * _‖ ^ 2
    rw [h₁,one_mul,Real.norm_eq_abs,sq_abs]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport hy,abs_zero,zero_mul]
    exact Real.sqrt_nonneg _

variable {v m} (hv : ‖v‖ = 1) (hm : m ≤ 3)
include hv hm

/-- The derivative along the rays, in `L²(dy)` at every time. -/
theorem cutResidual_rate_slice {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => slabRate S (D.cutResidual σ θ c x₀ m O v i) (t,y)) 2 volume ≤
      ENNReal.ofReal (rateCost K Λ * η) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hη := D.range.1
  have hz (y : R₂) : (t,y) ∈ 𝓧 := ⟨ht,mem_univ y⟩
  have hq (y : R₂) : ((t,D.X σ θ c t y) : Event) ∈ Lapse.slab S := ⟨ht,mem_univ _⟩
  let r : R₂ → ℝ := fun y => slabRate S (D.cutResidual σ θ c x₀ m O v i) (t,y)
  let a : R₂ → ℝ := fun y => D.cutoff σ θ c x₀ m y *
    √(∑ I, temporalArray D.toFields I ((D.chart σ θ).face c (t,y)) ^ 2)
  let A : R₂ → ℝ := fun y => √(∑ I, D.toBackground.array ((D.chart σ θ).face c (t,y)) I ^ 2)
  let b : R₂ → ℝ := fun y => K * (a y + A y)
  have hr : Continuous r := (slabRate_continuous D.T.pos
    (D.cutResidual_smooth σ θ c x₀ m O v i)).comp_continuous
      (continuous_const.prodMk continuous_id) hz
  have ha : Continuous a := ((D.graph_cutoffs_face σ θ c x₀).smooth m).continuous.mul
    (continuous_finsetSum _ fun I _ => (D.section_continuous σ θ c
      (D.conn_smooth 0 I.1.succ I.2.succ).continuousOn ht).pow 2).sqrt
  have hA : Continuous A := D.array_continuous σ θ c ht
  have hb : Continuous b := continuous_const.mul (ha.add hA)
  let d : R₂ → ℝ := fun y => max (|r y| - b y) 0
  have hd : Continuous d := (hr.abs.sub hb).max continuous_const
  have h₁ (y : R₂) : |r y| ≤ √2 * D.lengthW σ θ v (t,D.X σ θ c t y) + b y := by
    have h₀ : 0 ≤ D.cutoff σ θ c x₀ m y := ((D.graph_cutoffs_face σ θ c x₀).range m y).1
    have h₂ : D.cutoff σ θ c x₀ m y ≤ 1 := ((D.graph_cutoffs_face σ θ c x₀).range m y).2
    have h₃ := Background.rayRate_le D.toBackground σ θ v ht (D.bounded σ θ v hv _ (hq y)) i
    have h₄ : 0 ≤ D.lengthW σ θ v (t,D.X σ θ c t y) := PhaseSlab.size_nonneg _ _
    have h₅ : 0 ≤ A y := Real.sqrt_nonneg _
    change |slabRate S (D.cutResidual σ θ c x₀ m O v i) (t,y)| ≤ _
    rw [D.cutResidual_rate σ θ c x₀ m O v i ht y,abs_mul,abs_of_nonneg h₀]
    refine (mul_le_mul_of_nonneg_left h₃ h₀).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) h₄) h₂) ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left h₅ h₂)
  have h₂ : eLpNorm d 2 volume ≤ ENNReal.ofReal (√2) * ENNReal.ofReal (K*η) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := √2) (g := fun y =>
      D.toBackground.lengthW σ θ v (t,D.X σ θ c t y)) (.of_forall fun y => ?_) 2).trans
        (mul_le_mul_right (D.lengthW_slice σ θ c hv ht fun y => le_rfl) _)
    have h₄ : 0 ≤ D.lengthW σ θ v (t,D.X σ θ c t y) := PhaseSlab.size_nonneg _ _
    rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_of_nonneg h₄]
    exact max_le (by linarith [h₁ y]) (mul_nonneg (Real.sqrt_nonneg _) h₄)
  have h₃ : eLpNorm b 2 volume ≤ ENNReal.ofReal K * (ENNReal.ofReal (arrayConstant K Λ * η) +
      ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K*η))) := by
    refine (eLpNorm_const_smul_le (c := K) (f := fun y => a y + A y)).trans ?_
    rw [Real.enorm_of_nonneg hK]
    exact mul_le_mul_right ((eLpNorm_add_le ha.aestronglyMeasurable hA.aestronglyMeasurable
      (by norm_num)).trans (add_le_add (D.temporal_slice σ θ c x₀ m hm ht)
        (D.array_slice σ θ c ht))) _
  have h₄ (y : R₂) : ‖r y‖ ≤ d y + b y := by
    rw [Real.norm_eq_abs]
    linarith [le_max_left (|r y| - b y) 0]
  refine (eLpNorm_mono_real h₄).trans ((eLpNorm_add_le hd.aestronglyMeasurable
    hb.aestronglyMeasurable (by norm_num)).trans ((add_le_add h₂ h₃).trans_eq ?_))
  have ht₀ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  have ha₀ := arrayConstant_nonneg D.one D.one_ratio
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_add (by positivity)
    (by positivity),← ENNReal.ofReal_mul hK,← ENNReal.ofReal_add (by positivity) (by positivity),
    rateCost]
  congr 1
  ring

end SlabData

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (x₀ : Space) (m : ℕ)
  (O : Matrix (Fin 3) (Fin 3) ℝ) (v : planeAt θ) (i : Fin 3)

/-- The cut residual `ϑ_mF_i(0)` on the section, in the graph labels. -/
def cutResidual (y : R₂) : ℝ := D.cutoff σ θ c x₀ m y * D.residual σ θ O v i (D.graph σ θ (c,y))

/-- The matrix O is a rotation for the sign σ on a single slice, with the value at zero. -/
def Rotation (M : ℝ) : Prop := O ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
  ∀ (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ x₀ : Space, ∀ m ≤ 3, ∀ i : Fin 3,
    eLpNorm (D.cutResidual σ θ c x₀ m O v i) 2 volume ≤ ENNReal.ofReal (M*(√η+η))

end CapData

/-- The constants of the residual are nonnegative. -/
theorem rateCost_nonneg (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : 0 ≤ rateCost K Λ := by
  have hK₀ := zero_le_one.trans hK
  have h₁ := arrayConstant_nonneg hK hΛ
  have h₂ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  rw [rateCost]
  positivity

/-- **Lemma** `st:fd115-3:residual`. The constant M only depends on K and Λ. For each sign the
matrix O is chosen before the face, the unit angle direction and the center. -/
theorem residual_rotation (K Λ : ℝ) : ∃ M : ℝ, 0 < M ∧
    (∀ {p : Heat.Profiles} {S η : ℝ} (D : SlabData p K Λ S η) (σ : Sign),
      ∃ O, D.Rotation σ O M) ∧
    ∀ {η : ℝ} (D : CapData K Λ η) (σ : Sign), ∃ O, D.Rotation σ O M := by
  let M₀ := |initialCost K Λ| * √(graphConstant K Λ)
  have hM₀ : 0 ≤ M₀ := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hle {η : ℝ} (hη : 0 ≤ η) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a*√η + b*η ≤ max 1 (a+b) * (√η+η) := by
    have h := Real.sqrt_nonneg η
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (a+b)) (add_nonneg h hη))
    nlinarith [mul_nonneg ha hη,mul_nonneg hb h]
  refine ⟨max 1 (residualCost K Λ),zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro p S η D σ
    have hη := D.range.1
    have hR := rateCost_nonneg D.one D.one_ratio
    obtain ⟨R,-,H⟩ := D.initial_rotation
    refine ⟨σ.val • Rᵀ,(H σ).1,fun θ c v hv x₀ m hm i => ?_⟩
    have h₀ (x : Space) : |D.residual σ θ (σ.val • Rᵀ) v i (0,x)| ≤ |initialCost K Λ| * √η :=
      ((H σ).2 θ v hv i x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
    have hs := D.cutResidual_smooth σ θ c x₀ m (σ.val • Rᵀ) v i
    refine (ray_sup_two D.T.pos D.time hs).trans ((add_le_add
      (D.cutResidual_initial σ θ c x₀ m _ v i (by positivity) hm h₀)
        (slab_two_le (strip_measurable (slabRate_continuous D.T.pos hs)) D.time
          fun t ht => D.cutResidual_rate_slice σ θ c x₀ _ i hv hm ht)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hle hη hM₀ hR))
    ring
  · intro η D σ
    have hη := D.range.1
    have hR := rateCost_nonneg D.one D.one_ratio
    obtain ⟨R,-,H⟩ := D.initial_rotation
    refine ⟨σ.val • Rᵀ,(H σ).1,fun θ c v hv x₀ m hm i => ?_⟩
    have h₀ (x : Space) : |D.residual σ θ (σ.val • Rᵀ) v i x| ≤ |initialCost K Λ| * √η :=
      ((H σ).2 θ v hv i x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
    obtain ⟨hG,h₁,-,hA⟩ := D.cutoff_bounds σ θ c x₀ hm
    have hs : Function.support (D.cutResidual σ θ c x₀ m (σ.val • Rᵀ) v i) ⊆
        tsupport (D.cutoff σ θ c x₀ m) := fun y hy => by
      by_contra h
      refine hy ?_
      change D.cutoff σ θ c x₀ m y * _ = 0
      rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
    refine (support_two (M := |initialCost K Λ| * √η) (by positivity) hG hs hA fun y => ?_).trans
      (ENNReal.ofReal_le_ofReal (((le_of_eq ?_).trans (le_add_of_nonneg_right
        (mul_nonneg hR hη))).trans (hle hη hM₀ hR)))
    · rw [CapData.cutResidual,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h₁ y)).trans (h₀ _)
    · ring

end Curvature.Optical.Alignment
