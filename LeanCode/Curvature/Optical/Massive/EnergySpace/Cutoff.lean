import Curvature.Optical.Estimates.Cutoff
import Curvature.Optical.Massive.EnergySpace.Absorption
import Curvature.Measure.Mollifier.Product

/-!
# Compact localization of component weak derivatives

For `st:fm110-2:energy-space`, only the norm of the connection
on a compact cylinder is used to establish square integrability
of a localized flat derivative. The uniform estimate then uses
only its spatial L⁴ bound.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)

structure Bump where
  φ : X → ℝ
  regular : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  value : ∀ x, ‖φ x‖ ≤ 1
  bound : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1

namespace Bump

theorem exists_radius (n : ℕ) : ∃ η : Bump, ∀ x, ‖x‖ < n → η.φ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨χ,hχ,_,_,hv,_,_,hb,_⟩ := dilated_cutoff 2
  obtain ⟨b,hb⟩ := hb
  let R : ℝ := max b (n+1)
  have hn : (n:ℝ) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR : 0 < R := (Nat.cast_nonneg _).trans_lt hn
  let φ : X → ℝ := fun x => χ (R⁻¹ • x)
  have hm (x : X) : ‖R⁻¹ • x‖ = R⁻¹ * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hk : HasCompactSupport φ := by
    refine HasCompactSupport.intro (K := Metric.closedBall 0 (R*2)) (isCompact_closedBall _ _) ?_
    intro x hx
    refine (hv _).2.2 ?_
    rw [hm,le_inv_mul_iff₀ hR]
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact (lt_of_not_ge hx).le
  have hd (x) : ‖fderiv ℝ φ x‖ ≤ 1 := by
    rw [show φ = fun x => χ (R⁻¹ • x) from rfl,
      fderiv_dilate (hχ.differentiable (by simp)),norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hR,mul_one]
    exact (hb (mem_range_self _)).trans (le_max_left _ _)
  have hφ : ContDiff ℝ ∞ φ := by unfold φ; fun_prop
  refine ⟨⟨φ,hφ,hk,
    fun x => (Real.norm_of_nonneg (hv _).1.1).trans_le (hv _).1.2,hd⟩,?_⟩
  intro x hx
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (hx.trans hn))] with y hy
  refine (hv _).2.1 ?_
  rw [hm,inv_mul_le_iff₀ hR,mul_one]
  exact le_of_lt hy

variable (η : Bump) {s : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cut (v : Base → V) (z : Base) := η.φ z.2 • v z

theorem cut_mem {v : Base → V} (hv : MemLp v 2 (slab s)) :
    MemLp (η.cut v) 2 (slab s) ∧ eLpNorm (η.cut v) 2 (slab s) ≤ eLpNorm v 2 (slab s) := by
  have h : eLpNorm (η.cut v) 2 (slab s) ≤ eLpNorm v 2 (slab s) :=
    eLpNorm_mono fun z => by
      rw [cut,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (η.value _)
  exact ⟨⟨(η.regular.continuous.comp continuous_snd).aestronglyMeasurable.smul hv.1,
    h.trans_lt hv.2⟩,h⟩

def row (v : Base → V) (z : Base) : Gradient 2 V :=
  WithLp.toLp 2 fun i => fderiv ℝ η.φ z.2 (axis i) • v z

theorem row_mem {v : Base → V} (hv : MemLp v 2 (slab s)) :
    MemLp (η.row v) 2 (slab s) ∧
      eLpNorm (η.row v) 2 (slab s) ≤ 2 * eLpNorm v 2 (slab s) := by
  have hm : AEStronglyMeasurable (η.row v) (slab s) := by
    have hc : Continuous (fun z : Base × V => η.row (fun _ => z.2) z.1) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (((η.regular.continuous_fderiv (by simp)).comp continuous_fst.snd).clm_apply
          continuous_const).smul continuous_snd)
    exact hc.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hv.1)
  have h (z) (i : Fin 2) : ‖η.row v z i‖ ≤ ‖v z‖ := by
    change ‖fderiv ℝ η.φ z.2 (axis i) • v z‖ ≤ _
    rw [norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact ((fderiv ℝ η.φ z.2).le_opNorm _).trans (by rw [Sobolev.norm_axis,mul_one]; exact η.bound _)
  have hb : eLpNorm (η.row v) 2 (slab s) ≤ ENNReal.ofReal 2 * eLpNorm v 2 (slab s) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) _
    apply le_of_sq_le_sq _ (by positivity)
    rw [Sobolev.gradient_norm_sq,Fin.sum_univ_two]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h z 0) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h z 1) 2)).trans (by nlinarith [sq_nonneg ‖v z‖])
  rw [ENNReal.ofReal_ofNat] at hb
  exact ⟨⟨hm,hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hv.2)⟩,hb⟩

variable [FiniteDimensional ℝ V] {M : ℝ} (A : Shift s M V)
    {v : Base → V} {w : Base → Gradient 2 V}

theorem shift_mem (hv : MemLp v 2 (slab s)) :
    MemLp (A.apply (η.cut v)) 2 (slab s) := by
  obtain ⟨B,hB⟩ := ((show IsCompact (Icc 0 s) from isCompact_Icc).prod (show IsCompact (tsupport η.φ) from η.compact)
    ).exists_bound_of_continuousOn (f := A.B) (A.continuous.mono (prod_mono Subset.rfl (subset_univ _)))
  have hh : eLpNorm (A.apply (η.cut v)) 2 (slab s) ≤
      ENNReal.ofReal |B| * eLpNorm (η.cut v) 2 (slab s) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
    have ht : ∀ᵐ z ∂slab s, z.1 ∈ Icc 0 s :=
      Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ t ∂time s, t ∈ Icc 0 s from
        ae_restrict_mem measurableSet_Icc)
    filter_upwards [ht] with z hz
    by_cases h : z.2 ∈ tsupport η.φ
    · exact (A.B z).le_of_opNorm_le ((hB z ⟨hz,h⟩).trans (le_abs_self _)) _
    simp [Shift.apply,cut,image_eq_zero_of_notMem_tsupport h]
  exact ⟨A.measurable (η.cut_mem hv).1.1,hh.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (η.cut_mem hv).1.2)⟩

omit [FiniteDimensional ℝ V] in
theorem localized (hw : A.Weak v w) : A.Weak (η.cut v) (η.cut w + η.row v) := by
  intro i
  have h := (hw i).mul_cutoff (η := η.φ ∘ Prod.snd) (η.regular.comp contDiff_snd).contDiffOn
  have he (z : Base) : fderiv ℝ (η.φ ∘ Prod.snd) z (0,axis i) =
      fderiv ℝ η.φ z.2 (axis i) := by
    rw [fderiv_comp _ (η.regular.differentiable (by simp) _) differentiableAt_snd,
      fderiv_snd]
    rfl
  refine h.congr EventuallyEq.rfl (.of_forall fun z => ?_)
  simp only [Function.comp_apply,he,Shift.apply,cut,Pi.add_apply,PiLp.add_apply,
    PiLp.smul_apply,map_smul,smul_add]
  exact add_right_comm _ _ _

end Bump
end Curvature.Optical.Massive.EnergySpace
