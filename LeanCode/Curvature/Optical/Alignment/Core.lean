import Curvature.Optical.Alignment.Core.Endpoint
import Curvature.Optical.Alignment.Gradients
import Curvature.Optical.Planar.Cap.Static

/-!
# The endpoint bound on each core patch

Lemma `st:fd115-3:core`. Let `O` be a rotation of Lemma `st:fd115-3:residual` with constant M. On
every face, for every unit angle direction and center `x₀`, the residual `g(d_ωN[v],E_i) - (Ov)_i`
is at most `M'(√η + η)` along the whole ray if the ray meets the unit ball about `x₀`. The
constant only depends on the profiles, `K`, `Λ` and M. The slab and the single slice are both
cases of the endpoint estimate on a planar family. For a single slice the family is constant on a
time interval of length one.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant radius)
open Optical.AngularGeometry (frameLength)
open Optical.NormalData (Event Sign)
open ScreenEnergy (capFactor traceFactor)
open Sharp (Cutoff kernelConstant_pos)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

theorem row_constant {R L η : ℝ} (hR : 0 ≤ R) :
    (18:ℝ≥0∞) * (ENNReal.ofReal R * ENNReal.ofReal (L*η)) = ENNReal.ofReal (18*(R*L)*η) := by
  have h : (18:ℝ≥0∞) = ENNReal.ofReal 18 := by norm_num
  rw [h,← ENNReal.ofReal_mul hR,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The bound of the input of the endpoint estimate, where a is the bound of the cut gradient. -/
def coreSize (K M a : ℝ) : ℝ := |M| + componentConstant K + a

theorem coreSize_bounds {M a : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hη : 0 ≤ η) :
    0 ≤ coreSize K M a * (√η+η) ∧ M * (√η+η) ≤ coreSize K M a * (√η+η) ∧
      componentConstant K * η ≤ coreSize K M a * (√η+η) ∧ a * η ≤ coreSize K M a * (√η+η) := by
  have h₁ := Real.sqrt_nonneg η
  have h₂ := componentConstant_nonneg hK
  have h₃ := abs_nonneg M
  have h₄ : 0 ≤ √η + η := add_nonneg h₁ hη
  have h₅ : 0 ≤ coreSize K M a := add_nonneg (add_nonneg h₃ h₂) ha
  refine ⟨mul_nonneg h₅ h₄,mul_le_mul_of_nonneg_right ?_ h₄,?_,?_⟩
  · linarith [le_abs_self M,show coreSize K M a = |M| + componentConstant K + a from rfl]
  · refine mul_le_mul ?_ (by linarith) hη h₅
    linarith [show coreSize K M a = |M| + componentConstant K + a from rfl]
  · refine mul_le_mul ?_ (by linarith) hη h₅
    linarith [show coreSize K M a = |M| + componentConstant K + a from rfl]

theorem endpointCost_nonneg {X : ℝ → R₂ → Space} {J : ℝ → R₂ → ℝ} {x₀ : Space} {ϑ : ℕ → R₂ → ℝ}
    (H : GraphCutoffs K Λ S X J x₀ ϑ) (hK : 0 ≤ K) : 0 ≤ endpointCost K Λ := by
  have hG := H.constant_nonneg
  have hc₀ := Massive.Multiplier.cost_pos.le
  have hk₀ := (kernelConstant_pos 1).le
  have hb₀ : 0 ≤ Massive.Arrays.bulkCost (1/2) :=
    zero_le_one.trans (Massive.Arrays.one_le_bulkCost (by norm_num))
  have hn : 0 ≤ cutEntryCost K Λ 1 := add_nonneg zero_le_one (entryCost_nonneg hK hG 1)
  unfold endpointCost
  positivity

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) {O : Matrix (Fin 3) (Fin 3) ℝ} {v : planeAt θ} {M t : ℝ}

/-- The model is constant, so the frame derivatives of the residual are those of `w_i`. -/
theorem residual_frame (O : Matrix (Fin 3) (Fin 3) ℝ) (v : planeAt θ) (i : Fin 3)
    (ht : t ∈ Icc 0 S) (y : R₂) (b : Fin 2) :
    fderiv ℝ (fun y => D.residual σ θ O v i ((D.chart σ θ).face c (t,y))) y
      ((D.planar σ θ c).A.e t y b) =
        D.toBackground.compD σ θ v i ((D.chart σ θ).face c (t,y))
          ![(D.planar σ θ c).screen (t,y) b] := by
  refine (DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ)
    (f := fun y => D.toBackground.comp σ θ v i ((D.chart σ θ).face c (t,y))) _) _).trans ?_
  exact section_gradient (D.chart σ θ) c (D.toBackground.comp_smooth σ θ v i) (z := (t,y))
    ⟨ht,mem_univ y⟩ _

/-- The bound of the cut component gradient on a slab. -/
def rowCost (p : Heat.Profiles) (K Λ : ℝ) : ℝ :=
  18 * (rowFactor (coefficientCost K Λ (traceFactor K 0 2)) * listSize p K Λ)

include D σ θ c x₀ in
theorem rowCost_nonneg : 0 ≤ rowCost p K Λ :=
  mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans (rowFactor_one_le
    (coefficient_sizes D.one D.traceFactor_nonneg
      (D.cutoff_bounds σ θ c x₀ 0 (by norm_num)).1).1)) (D.listSize_bounds σ θ c x₀).2.2.2.2)

theorem core_pointwise (C : Cutoff) (hO : D.Rotation σ O M) (hv : ‖v‖ = 1) (i : Fin 3)
    (ht : t ∈ Icc 0 S) (y : R₂) : |D.cutResidual σ θ c x₀ 0 O v i (t,y)| ≤
      endpointCost K Λ * (coreSize K M (rowCost p K Λ) * (√η+η)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  obtain ⟨b₀,b₁,b₂,b₃⟩ := coreSize_bounds (M := M) D.one (D.rowCost_nonneg σ θ c x₀) D.range.1
  refine planar_endpoint (D.planar σ θ c).A (D.planar σ θ c).coordinates hK
    (D.graph_cutoffs_face σ θ c x₀)
      (F := fun z => D.residual σ θ O v i ((D.chart σ θ).face c z))
        (section_smooth (D.chart σ θ) c (D.residual_smooth σ θ v O i)) b₀ ?_ ?_ C ?_ ht y
  · intro m hm t ht
    refine le_trans (eLpNorm_mono_enorm fun y => ?_) ((hO.2 θ c v hv x₀ m hm i).trans
      (ENNReal.ofReal_le_ofReal b₁))
    rw [enorm_eq_self]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => ‖D.cutResidual σ θ c x₀ m O v i (t,y)‖ₑ) t ht
  · intro t ht
    refine le_trans (le_of_eq (eLpNorm_congr_ae (.of_forall fun y => ?_)))
      ((D.component_bound σ θ c hv i ht).trans (ENNReal.ofReal_le_ofReal b₂))
    simp only [D.residual_frame σ θ c O v i ht y]
    exact ((D.planar σ θ c).magnitude_frame _ (t,y)).trans (frameLength_single _ _) |>.symm
  · intro b
    refine ((D.gradient_row σ θ c x₀ C hv (m := 0) (by norm_num) i b).congr fun t ht y =>
      congrArg (D.cutoff σ θ c x₀ 0 y * ·) (D.residual_frame σ θ c O v i ht y b)).mono ?_
    rw [row_constant (zero_le_one.trans (rowFactor_one_le (coefficient_sizes D.one
      D.traceFactor_nonneg (D.cutoff_bounds σ θ c x₀ 0 (by norm_num)).1).1))]
    exact ENNReal.ofReal_le_ofReal b₃

end SlabData

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) {O : Matrix (Fin 3) (Fin 3) ℝ} {v : planeAt θ} {M : ℝ}

theorem residual_frame (O : Matrix (Fin 3) (Fin 3) ℝ) (v : planeAt θ) (i : Fin 3) (y : R₂)
    (b : Fin 2) : fderiv ℝ (fun y => D.residual σ θ O v i (D.capFace σ θ c y)) y
      ((D.leaf σ θ c).e y b) = D.compD σ θ v i (D.capFace σ θ c y)
        ![capScreen (D.leaf σ θ c) (D.graph σ θ) c y b] := by
  refine (DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ)
    (f := fun y => D.comp σ θ v i (D.capFace σ θ c y)) _) _).trans ?_
  have h : fderiv ℝ (D.comp σ θ v i ∘ D.capFace σ θ c) y ((D.leaf σ θ c).e y b) =
      fderiv ℝ (D.comp σ θ v i) (D.capFace σ θ c y)
        (fderiv ℝ (D.graph σ θ) (c,y) (0,(D.leaf σ θ c).e y b)) := by
    rw [fderiv_comp y ((D.comp_smooth σ θ v i).differentiable (by simp) _)
      ((D.capFace_smooth σ θ c).differentiable (by simp) y),ContinuousLinearMap.comp_apply,
      D.capFace_deriv]
  exact h.trans (congrArg (fderiv ℝ (D.comp σ θ v i) (D.capFace σ θ c y))
    ((D.phase σ).proj_eq (D.capFace σ θ c y) θ (D.screen_normal σ θ c y b))).symm

/-- The bound of the cut component gradient on a slice. -/
def rowCost (K Λ : ℝ) : ℝ :=
  18 * (rowFactor (coefficientCost K Λ (capFactor K 2)) * capListSize K Λ)

include D σ θ c x₀ in
theorem rowCost_nonneg : 0 ≤ rowCost K Λ := by
  refine mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans (rowFactor_one_le
    (coefficient_sizes D.one (D.capFactor_nonneg 2)
      (D.cutoff_bounds σ θ c x₀ (m := 0) (by norm_num)).1).1)) ?_)
  exact ((arrayConstant_nonneg D.one D.one_ratio).trans
    (arrayConstant_le D.one D.one_ratio)).trans (D.listSize_bounds σ θ c x₀).2.2.2

theorem core_pointwise (C : Cutoff) (p : Heat.Profiles) (hO : D.Rotation σ O M) (hv : ‖v‖ = 1)
    (i : Fin 3) (y : R₂) : |D.cutResidual σ θ c x₀ 0 O v i y| ≤
      endpointCost K Λ * (coreSize K M (rowCost K Λ) * (√η+η)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  obtain ⟨b₀,b₁,b₂,b₃⟩ := coreSize_bounds (M := M) D.one (D.rowCost_nonneg σ θ c x₀) D.range.1
  have hs : ContDiff ℝ ∞ fun y => D.residual σ θ O v i (D.capFace σ θ c y) :=
    ((D.comp_smooth σ θ v i).comp (D.capFace_smooth σ θ c)).sub contDiff_const
  refine planar_endpoint (Planar.Cap.static (D.leaf σ θ c))
    (Planar.Cap.static_coordinates _ (D.leaf_bounds σ θ c)) hK
      ((D.initial_face σ θ c).2.2.2 x₀).1
        (F := fun z : ℝ × R₂ => D.residual σ θ O v i (D.capFace σ θ c z.2))
          (hs.comp (contDiff_snd (E := ℝ) (F := R₂))).contDiffOn b₀ ?_ ?_ C ?_
            (t := 0) (left_mem_Icc.mpr zero_le_one) y
  · intro m hm t _
    exact (hO.2 θ c v hv x₀ m hm i).trans (ENNReal.ofReal_le_ofReal b₁)
  · intro t _
    refine le_trans (le_of_eq (eLpNorm_congr_ae (.of_forall fun y => ?_)))
      ((D.component_bound σ θ c hv i).trans (ENNReal.ofReal_le_ofReal b₂))
    refine Eq.trans ?_ ((capPlane_norm (D.leaf σ θ c) (D.graph σ θ) c (D.compD σ θ v i) y).trans
      (frameLength_single _ _)).symm
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun b _ =>
      congrArg (· ^ 2) (D.residual_frame σ θ c O v i y b))
  · intro b
    refine ((D.gradient_row σ θ c x₀ C hv p (m := 0) (by norm_num) i b).congr fun t _ y =>
      congrArg (D.cutoff σ θ c x₀ 0 y * ·) (D.residual_frame σ θ c O v i y b)).mono ?_
    rw [row_constant (zero_le_one.trans (rowFactor_one_le (coefficient_sizes D.one
      (D.capFactor_nonneg 2) (D.cutoff_bounds σ θ c x₀ (m := 0) (by norm_num)).1).1))]
    exact ENNReal.ofReal_le_ofReal b₃

end CapData

/-- **Lemma** `st:fd115-3:core`. The matrix O is any rotation of Lemma `st:fd115-3:residual` with
constant M. The new constant only depends on the profiles, `K`, `Λ` and M. -/
theorem core_bound (p : Heat.Profiles) (K Λ M : ℝ) : ∃ M' : ℝ, 0 < M' ∧
    (∀ {S η : ℝ} (D : SlabData p K Λ S η) (σ : Sign) (O : Matrix (Fin 3) (Fin 3) ℝ),
      D.Rotation σ O M → ∀ (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ (x₀ : Space) (y : R₂),
        (∃ t ∈ Icc 0 S, ‖D.X σ θ c t y - x₀‖ ≤ 1) → ∀ t ∈ Icc 0 S, ∀ i : Fin 3,
          |D.residual σ θ O v i (t,D.X σ θ c t y)| ≤ M' * (√η+η)) ∧
    ∀ {η : ℝ} (D : CapData K Λ η) (σ : Sign) (O : Matrix (Fin 3) (Fin 3) ℝ),
      D.Rotation σ O M → ∀ (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ (x₀ : Space) (y : R₂),
        ‖D.graph σ θ (c,y) - x₀‖ ≤ 1 → ∀ i : Fin 3,
          |D.residual σ θ O v i (D.graph σ θ (c,y))| ≤ M' * (√η+η) := by
  let C : Cutoff := Heat.Bands.Cutoff.standard
  let a := endpointCost K Λ * coreSize K M (SlabData.rowCost p K Λ)
  let b := endpointCost K Λ * coreSize K M (CapData.rowCost K Λ)
  refine ⟨max 1 (max a b),zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · rintro S η D σ O hO θ c v hv x₀ y ⟨r,hr,hy⟩ t ht i
    have h₁ : D.cutoff σ θ c x₀ 0 y = 1 := (D.graph_cutoffs_face σ θ c x₀).core 0 r hr y
      (hy.trans ((AngularCutoff.Translated.radii (Λ := Λ) D.one).2.2 0).1)
    have h₂ := D.core_pointwise σ θ c x₀ C hO hv i ht y
    rw [SlabData.cutResidual,h₁,one_mul,← mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right ((le_max_left a b).trans (le_max_right _ _))
      (add_nonneg (Real.sqrt_nonneg _) D.range.1))
  · intro η D σ O hO θ c v hv x₀ y hy i
    have h₁ : D.cutoff σ θ c x₀ 0 y = 1 := ((D.initial_face σ θ c).2.2.2 x₀).1.core 0 0
      (left_mem_Icc.mpr le_rfl) y
        (hy.trans ((AngularCutoff.Translated.radii (Λ := Λ) D.one).2.2 0).1)
    have h₂ := D.core_pointwise σ θ c x₀ C p hO hv i y
    rw [CapData.cutResidual,h₁,one_mul,← mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right ((le_max_right a b).trans (le_max_right _ _))
      (add_nonneg (Real.sqrt_nonneg _) D.range.1))

end Curvature.Optical.Alignment
