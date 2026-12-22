import Curvature.Optical.Massive.EnergySpace.Graph
import Curvature.Measure.Holder
import Curvature.Sharp.Sobolev.Real

/-!
# The integrated connection estimate

For `st:fm110-2:energy-space`, a real component connection enters
the flat weak derivative as a matrix correction. Its L⁴ bound on
each leaf suffices. The two norms under the square root are the
unweighted value and spatial derivative on the whole slab.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Euclidean (SliceGradient)
open Sharp.PlaneSobolev (C C_pos half_range)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Fourier.ProductL2 (slice slice_square)

abbrev Base := ℝ × X
abbrev Strip (s : ℝ) : Set Base := Icc 0 s ×ˢ univ

structure Shift (s M : ℝ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  B : Base → V →L[ℝ] Gradient 2 V
  continuous : ContinuousOn B (Strip s)
  four : ∀ t ∈ Icc 0 s, eLpNorm (fun x => B (t,x)) 4 volume ≤ ENNReal.ofReal M

namespace Shift

variable {s M : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Shift s M V)
    {v : Base → V} {g w : Base → Gradient 2 V}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def apply (v : Base → V) (z : Base) := A.B z (v z)

def Weak (v : Base → V) (w : Base → Gradient 2 V) : Prop :=
  ∀ i, HasWeakDeriv volume (openSlab s) [(0,axis i)] v (fun z => (w z + A.apply v z) i)

theorem measurable (hv : AEStronglyMeasurable v (slab s)) :
    AEStronglyMeasurable (A.apply v) (slab s) := by
  have ha : AEStronglyMeasurable A.B (slab s) := by
    rw [slab,time,Measure.restrict_prod_eq_prod_univ]
    exact A.continuous.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (ha.prodMk hv)

def factor (M : ℝ) := ENNReal.ofReal M ^ 2 * ENNReal.ofReal (C (1/2)) ^ 2

theorem factor_lt (M : ℝ) : factor M < ⊤ := by unfold factor; finiteness

theorem leaf {t : ℝ} (ht : t ∈ Icc 0 s) (u : Hs.realSpace 1 2 V)
    (hu : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] fun x => v (t,x))
    (d : L2Class 2 (Gradient 2 V)) (hd : HasWeakGradient ⊤ (Hs.realPhysical zero_le_one u) d) :
    eLpNorm (fun x => A.apply v (t,x)) 2 volume ^ 2 ≤
      factor M * (‖Hs.realPhysical zero_le_one u‖ₑ * ‖d‖ₑ) := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hc : Continuous (fun x => A.B (t,x)) := A.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) fun _ => ⟨ht,mem_univ _⟩
  have hh : eLpNorm (fun x => A.apply v (t,x)) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (Hs.realPhysical zero_le_one u) 4 volume := by
    refine le_trans (eLpNorm_le_mul_of_ae_le_mul (p := 4) (q := 4) (f := fun x => A.B (t,x))
      (g := ⇑(Hs.realPhysical zero_le_one u)) hc.aestronglyMeasurable
      (Lp.aestronglyMeasurable (Hs.realPhysical zero_le_one u)) zero_le_one ?_) ?_
    · filter_upwards [hu] with x hx
      rw [one_mul,hx]
      exact (A.B (t,x)).le_opNorm _
    rw [ENNReal.ofReal_one,one_mul]
    exact mul_le_mul_left (A.four t ht) _
  refine (pow_le_pow_left' hh 2).trans ?_
  rw [mul_pow,factor,mul_assoc]
  exact mul_le_mul_right (Sharp.PlaneSobolev.real_four_sq u d hd) _

private theorem product {U W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup W]
    {f : ℝ → U} {h : ℝ → W} (hf : MemLp f 2 (time s)) (hh : MemLp h 2 (time s)) :
    (∫⁻ t, ‖f t‖ₑ * ‖h t‖ₑ ∂time s) ≤ eLpNorm f 2 (time s) * eLpNorm h 2 (time s) := by
  simpa only [Pi.mul_apply,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq (time s) Real.HolderConjugate.two_two hf.1.enorm hh.1.enorm

theorem bound (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g) :
    eLpNorm (A.apply v) 2 (slab s) ^ 2 ≤
      factor M * (eLpNorm v 2 (slab s) * eLpNorm g 2 (slab s)) := by
  obtain ⟨U,hU⟩ := spatial_of_gradient hv hg
  obtain ⟨hv',ev⟩ := Planar.mem_time_slices hv
  obtain ⟨hg',eg⟩ := Planar.mem_time_slices hg.mem
  rw [← ev,← eg,slice_square,slab,lintegral_prod _ ((A.measurable hv.1).enorm.pow_const (2:ℕ))]
  refine le_trans ?_ (mul_le_mul_right (product hv' hg') _)
  rw [← lintegral_const_mul' _ _ (factor_lt M).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [hU.ae,hU.eq_ae hv,slice_graph hv hg,show ∀ᵐ t ∂time s, t ∈ Icc 0 s from
    ae_restrict_mem measurableSet_Icc] with t hu ht hd hm
  change Hs.realPhysical zero_le_one (U t) = slice volume v t at ht
  rw [← ht] at hd ⊢
  have hh := A.leaf hm (U t) hu _ hd
  rw [slice_square] at hh
  exact hh

theorem mem (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g) :
    MemLp (A.apply v) 2 (slab s) := by
  have hh := (A.bound hv hg).trans_lt (ENNReal.mul_lt_top (factor_lt _)
    (ENNReal.mul_lt_top hv.2 hg.mem.2))
  exact ⟨A.measurable hv.1,(ENNReal.pow_lt_top_iff.mp hh).resolve_right (by decide)⟩

end Shift
end Curvature.Optical.Massive.EnergySpace
