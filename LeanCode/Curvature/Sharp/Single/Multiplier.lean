import Curvature.Sharp.Setting.Mixed
import Curvature.Sharp.Single.Primitive
import Curvature.Sobolev.ThreeSmooth

/-!
# Multipliers with a common full-measure family of weak slice equations

The gradient belongs to the slab Hilbert space. Its representative and
the value representative may be changed independently on null sets.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

open Sobolev (HasWeakGradient Gradient)

abbrev PlaneGradient := Gradient 2 ℂ

variable {T : ℝ} {v u : ℝ × X → ℂ} {g h : ℝ × X → PlaneGradient}

theorem gradient_congr {f f' : X → ℂ} {G G' : X → PlaneGradient}
    (hw : HasWeakGradient ⊤ f G) (hf : f =ᵐ[volume] f') (hG : G =ᵐ[volume] G') :
    HasWeakGradient ⊤ f' G' := by
  have he : f =ᵐ[volume.restrict (⊤ : Opens X)] f' := ae_restrict_of_ae hf
  exact ⟨hw.1.congr he,fun i => (hw.2 i).congr he
    (ae_restrict_of_ae (hG.mono fun _ e => congrArg (fun y : PlaneGradient => y i) e))⟩

/-- The order of the quantifiers in `weak` includes all test functions
on each good slice, including tests depending on that slice. -/
structure HasM (T : ℝ) (v : ℝ × X → ℂ) (g : ℝ × X → PlaneGradient) : Prop where
  measurable : AEStronglyMeasurable v (slab T)
  finite : Q T v < ⊤
  gradient : MemLp g 2 (slab T)
  weak : ∀ᵐ t ∂time T, HasWeakGradient ⊤ (fun x => v (t,x)) (fun x => g (t,x))

namespace HasM

theorem congr (hv : HasM T v g) (he : v =ᵐ[slab T] u) (hh : g =ᵐ[slab T] h) :
    HasM T u h := by
  refine ⟨hv.measurable.congr he,(Q_congr he).symm.trans_lt hv.finite,hv.gradient.ae_eq hh,?_⟩
  filter_upwards [hv.weak,Measure.ae_ae_of_ae_prod he,Measure.ae_ae_of_ae_prod hh] with t hs hu hg
  exact gradient_congr hs hu hg

theorem unique (hv : HasM T v g) (hu : HasM T v h) : g =ᵐ[slab T] h := by
  have hm := (hv.gradient.sub hu.gradient).1
  have he : eLpNorm (g-h) 2 (slab T) = 0 := by
    rw [← tx_two hm,tx]
    refine (eLpNorm_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (eLpNorm_zero ..)
    filter_upwards [hv.weak,hu.weak] with t ht ht'
    have hh := ht.unique ht'
    rw [show (↑(⊤ : Opens X) : Set X) = univ from rfl,Measure.restrict_univ] at hh
    refine (eLpNorm_congr_ae (g := (0 : X → PlaneGradient)) ?_).trans (eLpNorm_zero ..)
    filter_upwards [hh] with x hx
    change g (t,x) = h (t,x) at hx
    rw [Pi.sub_apply,hx,sub_self,Pi.zero_apply]
  filter_upwards [(eLpNorm_eq_zero_iff hm two_ne_zero).mp he] with z hz
  exact sub_eq_zero.mp hz

end HasM

/-- The actual almost-everywhere classes of Definition 23.16. -/
structure Multiplier (T : ℝ) where
  val : (ℝ × X) →ₘ[slab T] ℂ
  grad : Lp PlaneGradient 2 (slab T)
  property : HasM T val grad

namespace Multiplier

def ofMem (hv : HasM T v g) : Multiplier T :=
  ⟨AEEqFun.mk v hv.measurable,hv.gradient.toLp g,
    hv.congr (AEEqFun.coeFn_mk ..).symm hv.gradient.coeFn_toLp.symm⟩

theorem ofMem_val (hv : HasM T v g) : ⇑(ofMem hv).val =ᵐ[slab T] v := AEEqFun.coeFn_mk ..
theorem ofMem_grad (hv : HasM T v g) : ⇑(ofMem hv).grad =ᵐ[slab T] g := hv.gradient.coeFn_toLp

@[ext] theorem ext {a b : Multiplier T} (he : ⇑a.val =ᵐ[slab T] b.val) : a = b := by
  obtain ⟨av,ag,ah⟩ := a
  obtain ⟨bv,bg,bh⟩ := b
  have h : av = bv := AEEqFun.ext he
  subst bv
  have hg : ag = bg := Lp.ext (ah.unique bh)
  subst bg
  rfl

def M (a : Multiplier T) : ℝ≥0∞ := ‖a.grad‖ₑ + Q T a.val

theorem M_finite (a : Multiplier T) : a.M < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨enorm_lt_top,a.property.finite⟩

theorem ofMem_size (hv : HasM T v g) :
    (ofMem hv).M = eLpNorm g 2 (slab T) + Q T v := by
  rw [M,Lp.enorm_def,eLpNorm_congr_ae (ofMem_grad hv),Q_congr (ofMem_val hv)]

end Multiplier
end Curvature.Sharp
