import Curvature.Optical.FixedFace.Cap.Initial
import Curvature.Optical.FixedFace.EnergyProjections

/-!
# The half-order norms on the initial cut are of size η

Lemma `st:fd109-1:energy-initial`. All five fields are combinations of images of the coframe with
the coefficients `±k_ij` and `±a_i`. The fourth power norm of `|A|+|χ|+|k|+|a|` on the initial cut
is bounded by the entry bounds and by the initial bound for χ, so the constant of the multiplier
estimate depends only on K and Λ, and the Fourier norms of the coefficients are of size η.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one two)
open Bel (ChartPoint ChartSpace)
open CapBundle (mulCost mulCost_pos)
open Cylinder (Base domain)
open Heat.Plane (X)
open Lapse.Framed (len len_nonneg)
open PlaneEnergy (form)
open Projection
open ShortNull (flatHalf)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {t : ℝ} (ht : t ∈ Icc 0 s)

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs

/-! ## The five fields on a cut -/

/-- The sum of the Fourier norms of order one half of all entries `k_ij` and `a_i` on a cut. -/
def entryHalf (t : ℝ) : ℝ≥0∞ := ∑ j, flatHalf fun x : X => allEntries B j (C.faceIn v (t,x))

private theorem pair_half (t : ℝ) :
    ∑ q, flatHalf (fun x => secondEntries B q (C.faceIn v (t,x))) ≤ C.entryHalf v t := by
  rw [entryHalf,Fintype.sum_sum_type]
  exact le_self_add

theorem second_half {b : ℝ} (hb : 0 ≤ b) (hG : eLpNorm
    (fun x : X => 4 * C.coframeSize v hs (t,x)) 4 ((𝓗).area t) ≤ ENNReal.ofReal b) :
    C.sliceHalf v hs ht (fun y => two (B.product.k (C.faceIn v (t,y)))) ≤
    ENNReal.ofReal (mulCost K 1 (2 * b)) * C.entryHalf v t := by
  have h₁ : eLpNorm (fun x : X => 4 * C.coframeSize v hs (t,x)) 4 (C.restricted v hs ht 2).plane.μ ≤
    ENNReal.ofReal b := hG
  have h₂ (q : Fin 3 × Fin 3) (x : X) (a : Fin 2) :
      ‖(C.restricted v hs ht 2).gradient (C.pairEntries v hs ht q) x a‖ ≤
        4 * C.coframeSize v hs (t,x) := by
    refine (C.pairEntries_gradient v hs ht q x a).trans ?_
    have h₃ := len_nonneg B.spatial (C.faceIn v (t,x))
    have h₄ := C.turnSize_nonneg v hs (t,x)
    rw [coframeSize]
    linarith only [h₃,h₄]
  have h₃ (x : X) : (C.sliceFrame v hs ht).entries
      (fun y => two (B.product.k (C.faceIn v (t,y)))) x =
        ∑ q, ((1:ℝ) * secondEntries B q (C.faceIn v (t,x))) • C.pairEntries v hs ht q x := by
    simp only [one_mul]
    exact C.second_entries v hs ht x
  exact ((C.restricted v hs ht 2).half_images (C.pairEntries_smooth v hs ht)
    (fun q x => (C.pairEntries_length v hs ht q x).le) h₂ hb h₁ (c := fun _ => 1)
    (fun _ => abs_one.le) h₃).trans (mul_le_mul_right (C.pair_half v t) _)

theorem form_half {b : ℝ} (hb : 0 ≤ b) (hG : eLpNorm
    (fun x : X => 4 * C.coframeSize v hs (t,x)) 4 ((𝓗).area t) ≤ ENNReal.ofReal b) :
    C.formHalf v hs ht (fun y => C.formMap v hs (𝓐).K (t,y)) ≤
      ENNReal.ofReal (mulCost K 1 (2 * b)) * C.entryHalf v t := by
  have h₁ : eLpNorm (fun x : X => 4 * C.coframeSize v hs (t,x)) 4
    (C.cylinderForms v hs ht).plane.μ ≤ ENNReal.ofReal b := hG
  have h₃ (x : X) : (C.ambientFrame v hs ht).mapEntries (C.sliceFrame v hs ht)
      (fun y => C.formMap v hs (𝓐).K (t,y)) x =
        ∑ q, ((1:ℝ) * secondEntries B q (C.faceIn v (t,x))) • C.pairEntries v hs ht q x := by
    simp only [one_mul]
    exact (C.form_entries v hs ht x).trans (C.second_entries v hs ht x)
  exact ((C.cylinderForms v hs ht).half_images (C.pairEntries_smooth v hs ht)
    (fun q x => (C.pairEntries_length v hs ht q x).le) (C.pairEntries_form v hs ht) hb h₁
    (c := fun _ => 1) (fun _ => abs_one.le) h₃).trans (mul_le_mul_right (C.pair_half v t) _)

theorem screen_half {b : ℝ} (hb : 0 ≤ b) (hG : eLpNorm
    (fun x : X => 4 * C.coframeSize v hs (t,x)) 4 ((𝓗).area t) ≤ ENNReal.ofReal b)
    {e : ℝ} (he : |e| ≤ 1) : C.screenHalf v hs ht (fun y => form
    ((C.faceField v fun p => one (C.kappa p + e • acceleration B p)) (t,y))) ≤
      ENNReal.ofReal (mulCost K 1 (2 * b)) * C.entryHalf v t := by
  have h₁ : eLpNorm (fun x : X => 4 * C.coframeSize v hs (t,x)) 4 (C.cotangent v hs ht).plane.μ ≤
    ENNReal.ofReal b := hG
  have h₂ (j) (x : X) : ‖(C.sectionFrame v hs ht).entries
      (fun y => form (C.screenImage v j (t,y))) x‖ ≤ 1 :=
    (C.section_length v hs ht (C.screenImage v j) x).trans_le
      (C.screenImage_length v hs (cut_mem ht x) j)
  have h₃ (j) (x : X) (a : Fin 2) : ‖(C.cotangent v hs ht).gradient
      ((C.sectionFrame v hs ht).entries fun y => form (C.screenImage v j (t,y))) x a‖ ≤
        4 * C.coframeSize v hs (t,x) :=
    (C.section_gradient_length v hs ht (C.screenImage_smooth v hs j) x a).trans_le
      (C.screenImage_cov v hs (cut_mem ht x) a j)
  exact (C.cotangent v hs ht).half_images
    (fun j => C.section_entries_smooth v hs ht (C.screenImage_smooth v hs j)) h₂ h₃ hb h₁
    (signs_le he) (g := fun j x => allEntries B j (C.faceIn v (t,x)))
    (C.screen_combination v hs ht e)

theorem defect_half {b : ℝ} (hb : 0 ≤ b) (hG : eLpNorm
    (fun x : X => 4 * C.coframeSize v hs (t,x)) 4 ((𝓗).area t) ≤ ENNReal.ofReal b) :
    C.sliceHalf v hs ht (fun y => slabScalar C.deltaMinus (C.faceIn v (t,y))) ≤
      ENNReal.ofReal (mulCost K 1 (2 * b)) * C.entryHalf v t := by
  have h₁ : eLpNorm (fun x : X => 4 * C.coframeSize v hs (t,x)) 4 (C.restricted v hs ht 0).plane.μ ≤
    ENNReal.ofReal b := hG
  have h₀ (j) : ContDiff ℝ ∞ ((C.sliceFrame v hs ht).entries
      fun y => slabScalar (C.normalImage j) (C.faceIn v (t,y))) :=
    (C.sliceFrame v hs ht).entries_smooth (cut_smooth ht
      ((slabScalar_smooth (C.normalImage_smooth j)).comp (C.faceIn_on v hs) (C.faceIn_maps v hs)))
  have h₂ (j) (x : X) : ‖(C.sliceFrame v hs ht).entries
      (fun y => slabScalar (C.normalImage j) (C.faceIn v (t,y))) x‖ ≤ 1 := by
    refine le_trans (le_of_eq ?_) (C.normalImage_length v hs (cut_mem ht x) j)
    rw [EuclideanSpace.norm_eq,Fintype.sum_unique,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]
    rfl
  have h₃ (j) (x : X) (a : Fin 2) : ‖(C.restricted v hs ht 0).gradient
      ((C.sliceFrame v hs ht).entries
        fun y => slabScalar (C.normalImage j) (C.faceIn v (t,y))) x a‖ ≤
          4 * C.coframeSize v hs (t,x) :=
    (C.scalar_gradient_length v hs ht (C.normalImage_smooth j) x a).trans_le
      (C.normalImage_cov v hs (cut_mem ht x) a j)
  exact (C.restricted v hs ht 0).half_images h₀ h₂ h₃ hb h₁ (signs_le (e := -1) (by norm_num))
    (g := fun j x => allEntries B j (C.faceIn v (t,x))) (C.normal_combination v hs ht)

/-- The sum of the geometric norms of `H^{1/2}(P_0)` of k, `𝒦`, κ, `κ̄` and `δ-a_V`. The first is
the norm of the restricted slice tensors of rank two, the second the one of the cylinder forms, and
the last the one of the scalars. -/
def initialHalf : ℝ≥0∞ :=
  let h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr hs.1.le
  C.sliceHalf v hs h₀ (fun y => two (B.product.k (C.faceIn v (0,y)))) +
    C.formHalf v hs h₀ (fun y => C.formMap v hs (𝓐).K (0,y)) +
      C.screenHalf v hs h₀ (fun y => form (C.energyField v 0 (0,y))) +
        C.screenHalf v hs h₀ (fun y => form (C.energyField v 1 (0,y))) +
          C.sliceHalf v hs h₀ (fun y => slabScalar C.deltaMinus (C.faceIn v (0,y)))

theorem initialHalf_le {b : ℝ} (hb : 0 ≤ b) (hG : eLpNorm
    (fun x : X => 4 * C.coframeSize v hs (0,x)) 4 ((𝓗).area 0) ≤ ENNReal.ofReal b) :
    C.initialHalf v hs ≤
      5 * (ENNReal.ofReal (mulCost K 1 (2 * b)) * C.entryHalf v 0) := by
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr hs.1.le
  have h₁ : C.energyField v 0 = C.faceField v fun p => one (C.kappa p + (0:ℝ) • acceleration B p) :=
    congrArg (C.faceField v) (funext fun p => congrArg one
      (ContinuousLinearMap.ext fun w => by
        rw [add_apply,smul_apply,zero_smul,add_zero]))
  have h₂ : C.energyField v 1 =
      C.faceField v fun p => one (C.kappa p + (-1:ℝ) • acceleration B p) :=
    congrArg (C.faceField v) (funext fun p => congrArg one
      (ContinuousLinearMap.ext fun w => by
        rw [kappaBar,sub_apply,add_apply,smul_apply,smul_eq_mul,neg_one_mul,sub_eq_add_neg]))
  have e₁ := C.screen_half v hs h₀ hb hG (e := 0) (by norm_num)
  have e₂ := C.screen_half v hs h₀ hb hG (e := -1) (by norm_num)
  rw [← h₁] at e₁
  rw [← h₂] at e₂
  refine (add_le_add (add_le_add (add_le_add (add_le_add (C.second_half v hs h₀ hb hG)
    (C.form_half v hs h₀ hb hG)) e₁) e₂) (C.defect_half v hs h₀ hb hG)).trans_eq ?_
  ring

/-! ## The coefficients on the initial cut -/

variable {C v}

theorem coframe_four {h e : ℝ} (F : Face C v s h) (he : 0 ≤ e)
    (hk : C.sectionSize v F.time (secondEntries B) 0 ≤ ENNReal.ofReal e)
    (ha : C.sectionSize v F.time B.aa 0 ≤ ENNReal.ofReal e)
    (hA : C.sectionSize v F.time B.spatial 0 ≤ ENNReal.ofReal e) :
    eLpNorm (fun x : X => 4 * C.coframeSize v F.time (0,x)) 4 (F.plane.area 0) ≤
      ENNReal.ofReal (4 * (e + (K * η + 2 * e))) := by
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr F.time.1.le
  have h₀' : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,F.time.1.le.trans F.time.2⟩
  have hK : 0 ≤ K * η := mul_nonneg (zero_le_one.trans C.one_le) B.range.1
  have hc {f : Base → ℝ} (hf : ContinuousOn f (domain s)) :
      AEStronglyMeasurable (fun x : X => f (0,x)) (F.plane.area 0) :=
    (hf.comp_continuous (continuous_const.prodMk continuous_id)
      fun x => cut_mem h₀ x).aestronglyMeasurable
  have m₁ : AEStronglyMeasurable (fun x => len B.spatial (C.faceIn v (0,x))) (F.plane.area 0) :=
    (C.section_continuous v (len_on B.spatial_smooth) h₀').aestronglyMeasurable
  have m₂ := hc (F.plane.length_continuous (C.shear_smooth v F.time))
  have m₃ := hc (C.fieldSize_continuous v F.time)
  have b₁ : eLpNorm (fun x => len B.spatial (C.faceIn v (0,x))) 4 (F.plane.area 0) ≤
      ENNReal.ofReal e := le_add_self.trans hA
  have b₂ : eLpNorm (fun x => F.plane.length (C.shear v) (0,x)) 4 (F.plane.area 0) ≤
      ENNReal.ofReal (K * η) := le_add_self.trans F.initial
  have b₃ := (field_cap (hs := F.time) he hk ha).2
  have hs := (eLpNorm_add_le m₁ (m₂.add m₃) (by norm_num)).trans
    (add_le_add b₁ ((eLpNorm_add_le m₂ m₃ (by norm_num)).trans (add_le_add b₂ b₃)))
  rw [← ENNReal.ofReal_add hK (by positivity),← ENNReal.ofReal_add he (by positivity)] at hs
  refine (eLpNorm_const_smul (4:ℝ) (fun x => C.coframeSize v F.time (0,x)) 4 _).trans_le ?_
  rw [Real.enorm_eq_ofReal (by norm_num),ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right hs _

end Charts

/-- **Lemma** `st:fd109-1:energy-initial`. The geometric norms of order one half on the initial cut
of k, `𝒦`, κ, `κ̄` and `δ-a_V` are of size η, with a constant chosen before the data. -/
theorem energy_initial (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      C.initialHalf v F.time ≤ ENNReal.ofReal (c*η) := by
  obtain ⟨c,hc,H⟩ := entry_cap K Λ hK hΛ
  have hK₀ := zero_lt_one.trans_le hK
  let b := 4 * (c + (K + 2 * c))
  have hb : 0 ≤ b := by positivity
  have hm := mulCost_pos hK zero_le_one (mul_nonneg zero_le_two hb)
  refine ⟨5 * (mulCost K 1 (2 * b) * (2 * c)),by positivity,fun S η B C v s h F => ?_⟩
  have hη := B.range.1
  have he : 0 ≤ c * η := mul_nonneg hc.le hη
  obtain ⟨hk,ha,hA⟩ := (H S η B C v s h F).1 0 (left_mem_Icc.mpr F.time.1.le)
  have hbη : 4 * (c * η + (K * η + 2 * (c * η))) ≤ b := by
    have h₁ := mul_le_of_le_one_right hc.le B.range.2
    have h₂ := mul_le_of_le_one_right hK₀.le B.range.2
    linarith only [h₁,h₂]
  have hG := (Charts.coframe_four F he hk ha hA).trans (ENNReal.ofReal_le_ofReal hbη)
  have hh : C.entryHalf v 0 ≤ ENNReal.ofReal (2 * (c * η)) := by
    rw [Charts.entryHalf,Fintype.sum_sum_type,two_mul,ENNReal.ofReal_add he he]
    exact add_le_add ((le_self_add.trans le_self_add).trans hk)
      ((le_self_add.trans le_self_add).trans ha)
  refine (C.initialHalf_le v F.time hb hG).trans ((mul_le_mul_right (mul_le_mul_right hh _)
    _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hm.le,show (5:ℝ≥0∞) = ENNReal.ofReal 5 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact congrArg ENNReal.ofReal (by ring)

end Curvature.Optical.FixedFace
