import Curvature.Initial.ScalarAssembly.Rays
import Curvature.Initial.Differentiate.Basic

/-!
# Frequency cutoffs and bands

Definition 63.3, `st:scalar-assembly:setting` (N5),(N6),(N8).
All cutoffs act on the original L² classes, including when a
partition vanishes on an entire patch. Angular multipliers have
specified zero values at the origin. The radial shells use a
strict upper endpoint and do not depend on any angular partition.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D)
open Differentiate (unit unit_measurable)

structure Mask (m : Space → ℝ) : Prop where
  measurable : Measurable m
  range : ∀ ξ, m ξ ∈ Icc 0 1

namespace Mask
variable {m : Space → ℝ} (h : Mask m)

def apply (m : Space → ℝ) (f : D) (ξ : Space) := m ξ • f.val ξ

include h in
theorem mem (f : D) : MemLp (apply m f) 2 volume := by
  refine (Lp.memLp f.val).mono (h.measurable.aestronglyMeasurable.smul (Lp.memLp f.val).1) ?_
  exact .of_forall fun ξ => by
    rw [apply,norm_smul,Real.norm_of_nonneg (h.range ξ).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.range ξ).2

def cut (f : D) : D :=
  ⟨(h.mem f).toLp _,radius f,radius_pos f,by
    filter_upwards [support f,(h.mem f).coeFn_toLp] with ξ he hv hx
    exact hv.trans (by rw [apply,he hx,smul_zero])⟩

theorem cut_ae (f : D) : ⇑(h.cut f).val =ᵐ[volume] apply m f := (h.mem f).coeFn_toLp

def op : D →ₗ[ℂ] D where
  toFun := h.cut
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    refine (h.cut_ae (f+g)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [h.cut_ae f,h.cut_ae g,Lp.coeFn_add f.val g.val] with ξ hf hg he
    change (f+g).val ξ = _ at he
    rw [Pi.add_apply,hf,hg,apply,he,Pi.add_apply,smul_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    apply Lp.ext
    refine (h.cut_ae (c • f)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [h.cut_ae f,Lp.coeFn_smul c f.val] with ξ hf he
    change (c • f).val ξ = _ at he
    rw [Pi.smul_apply,hf,apply,he,Pi.smul_apply,smul_comm]
    rfl

theorem op_ae (f : D) : ⇑(h.op f).val =ᵐ[volume] fun ξ => m ξ • f.val ξ := h.cut_ae f

theorem norm_le (f : D) : ‖(h.op f).val‖ ≤ ‖f.val‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h.op_ae f] with ξ hξ
  rw [hξ,norm_smul,Real.norm_of_nonneg (h.range ξ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.range ξ).2

end Mask

def angular (a : Sphere → ℝ) (ξ : Space) := if ξ = 0 then 0 else a (unit ξ)

theorem angular_mask {a : Sphere → ℝ} (ha : Measurable a) (hr : ∀ w, a w ∈ Icc 0 1) :
    Mask (angular a) := by
  refine ⟨Measurable.ite (measurableSet_singleton _) measurable_const
    (ha.comp unit_measurable),fun ξ => ?_⟩
  rw [angular]
  split
  · exact left_mem_Icc.mpr zero_le_one
  exact hr _

def band (Λ B : ℝ) : Submodule ℂ D where
  carrier := {f | ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → f.val ξ = 0}
  zero_mem' := (Lp.coeFn_zero ℂ 2 volume).mono fun _ he _ => he
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg,Lp.coeFn_add f.val g.val] with ξ ha hb he hx
    change (f+g).val ξ = _ at he
    rw [he,Pi.add_apply,ha hx,hb hx,zero_add]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf,Lp.coeFn_smul c f.val] with ξ ha he hx
    change (c • f).val ξ = _ at he
    rw [he,Pi.smul_apply,ha hx,smul_zero]

theorem Mask.preserves {m : Space → ℝ} (h : Mask m) {Λ B : ℝ} {f : D} (hf : f ∈ band Λ B) :
    h.op f ∈ band Λ B := by
  filter_upwards [hf,h.op_ae f] with ξ ha he hx
  rw [he,ha hx,smul_zero]

theorem band_annular {Λ B : ℝ} (hΛ : 1 ≤ Λ) (hB : 2 ≤ B) {f : D} (hf : f ∈ band Λ B) :
    f.val ∈ Inversion.Dstar := by
  have hp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hb : 1 ≤ B := by linarith
  have he : Λ/B ≤ B*Λ := (div_le_self hp.le hb).trans (le_mul_of_one_le_left hp.le hb)
  exact ⟨⟨Λ/B,B*Λ,by positivity,he⟩,hf⟩

def shell : ℕ → Set Space
  | 0 => {ξ | ‖ξ‖ < 1}
  | j+1 => {ξ | ‖ξ‖ ∈ Ico ((2:ℝ)^j) (2^(j+1))}

theorem measurable_shell (j : ℕ) : MeasurableSet (shell j) := by
  cases j with
  | zero => exact measurableSet_lt measurable_norm measurable_const
  | succ k => exact measurable_norm measurableSet_Ico

theorem shell_mask (j : ℕ) : Mask ((shell j).indicator (fun _ => 1)) := by
  refine ⟨measurable_const.indicator (measurable_shell j),fun ξ => ?_⟩
  by_cases hx : ξ ∈ shell j
  · rw [indicator_of_mem hx]
    exact right_mem_Icc.mpr zero_le_one
  rw [indicator_of_notMem hx]
  exact left_mem_Icc.mpr zero_le_one

def block (j : ℕ) := (shell_mask j).op

theorem block_ae (j : ℕ) (f : D) :
    ⇑(block j f).val =ᵐ[volume] (shell j).indicator (⇑f.val) := by
  refine ((shell_mask j).op_ae f).trans (.of_forall fun ξ => ?_)
  dsimp only
  by_cases hx : ξ ∈ shell j
  · rw [indicator_of_mem hx,indicator_of_mem hx,one_smul]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_smul]

end Curvature.Initial.ScalarAssembly
