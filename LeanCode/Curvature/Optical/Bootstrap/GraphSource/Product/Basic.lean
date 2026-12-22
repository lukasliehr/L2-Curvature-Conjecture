import Curvature.Optical.Bootstrap.GraphSource.Four
import Curvature.Optical.Planar.Bands.Time

/-!
# Products in the dual fourth-power space

For `st:fd113-1:graph-source` transfer the bounds through the continuous
representatives at every time. The curvature factor is integrated in
time, without taking any quantitative supremum of its spatial norm.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X time slab tx)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1:ℝ≥0∞) ≤ 4/3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num⟩
local instance : ENNReal.HolderTriple 4 2 (4/3) :=
  ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩

variable {s K : ℝ} {a D L : ℝ≥0∞} {E V W : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f g : PlaneEvent → E} {u : PlaneEvent → V} {v : PlaneEvent → W}

def Path (s : ℝ) (f : PlaneEvent → E) :=
  ∃ x : Time s → Lp E (4/3) (volume : Measure X), Continuous x ∧
    ∀ t, ⇑(x t) =ᵐ[volume] (fun y => f (t,y))

structure Remainder (s : ℝ) (f : PlaneEvent → E) (D : ℝ≥0∞) : Prop where
  path : Path s f
  bound : tx s 2 (4/3) f ≤ D

theorem tx_eq [Fact (1 ≤ a)] {x : Time s → Lp E a (volume : Measure X)}
    (he : ∀ t, ⇑(x t) =ᵐ[volume] (fun y => f (t,y))) :
    tx s 2 a f = eLpNorm x 2 (intervalMeasure s) := by
  rw [tx,Planar.Bands.norm_time]
  refine eLpNorm_congr_enorm_ae (.of_forall fun t => ?_)
  rw [enorm_eq_self,Lp.enorm_def,eLpNorm_congr_ae (he t)]

theorem Remainder.mono (h : Remainder s f D) (hle : D ≤ L) : Remainder s f L :=
  ⟨h.path,h.bound.trans hle⟩

theorem Remainder.congr (h : Remainder s f D) (he : EqOn f g (Planar.strip s)) :
    Remainder s g D := by
  obtain ⟨x,hx,hx'⟩ := h.path
  have hh (t : Time s) : ⇑(x t) =ᵐ[volume] fun y => g (t,y) :=
    (hx' t).trans (.of_forall fun y => he ⟨t.property,mem_univ _⟩)
  exact ⟨⟨x,hx,hh⟩,(tx_eq hh).trans_le ((tx_eq hx').symm.trans_le h.bound)⟩

theorem Remainder.add (h : Remainder s f D) (k : Remainder s g L) :
    Remainder s (fun z => f z + g z) (D+L) := by
  obtain ⟨x,hx,hx'⟩ := h.path
  obtain ⟨y,hy,hy'⟩ := k.path
  have he (t : Time s) : ⇑(x t + y t) =ᵐ[volume] fun w => f (t,w) + g (t,w) :=
    (Lp.coeFn_add _ _).trans ((hx' t).add (hy' t))
  refine ⟨⟨_,hx.add hy,he⟩,?_⟩
  rw [tx_eq (x := x+y) he]
  exact (eLpNorm_add_le hx.aestronglyMeasurable hy.aestronglyMeasurable (by norm_num)).trans
    (add_le_add ((tx_eq hx').symm.trans_le h.bound) ((tx_eq hy').symm.trans_le k.bound))

variable [NormedSpace ℝ E] [NormedSpace ℝ V] [NormedSpace ℝ W]

theorem Remainder.smul (h : Remainder s f D) (c : ℝ) :
    Remainder s (fun z => c • f z) (‖c‖ₑ * D) := by
  obtain ⟨x,hx,hx'⟩ := h.path
  have he (t : Time s) : ⇑(c • x t) =ᵐ[volume] fun w => c • f (t,w) :=
    (Lp.coeFn_smul _ _).trans ((hx' t).const_smul c)
  refine ⟨⟨_,hx.const_smul c,he⟩,?_⟩
  rw [tx_eq (x := c • x) he,eLpNorm_const_smul]
  exact mul_le_mul_right ((tx_eq hx').symm.trans_le h.bound) _

theorem product_bound (B : V →L[ℝ] W →L[ℝ] E)
    (hu : Quartic s u K) (hv : ClassicalPath (s := s) v)
    (hm : AEStronglyMeasurable v (slab s)) :
    Remainder s (fun z => B (u z) (v z)) (‖B‖ₑ * ENNReal.ofReal K * eLpNorm v 2 (slab s)) := by
  obtain ⟨x,hx,hx'⟩ := hu
  obtain ⟨y,hy,hy'⟩ := hv
  let T := B.holderL (volume : Measure X) 4 2 (4/3)
  let r := fun t => T (x t) (y t)
  have he (t : Time s) : ⇑(r t) =ᵐ[volume] fun w => B (u (t,w)) (v (t,w)) :=
    (B.coeFn_holder (r := 4/3) (x t) (y t)).trans
      (((hx' t).1.and (hy' t)).mono fun _ hz => congrArg₂ (fun a b => B a b) hz.1 hz.2)
  refine ⟨⟨r,(T.continuous.comp hx).clm_apply hy,he⟩,?_⟩
  rw [tx_eq (x := r) he,← Sharp.tx_two hm,tx_eq hy',← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun t =>
    (B.norm_holder_apply_apply_le (r := 4/3) (x t) (y t)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx' t).2 (norm_nonneg B))
        (norm_nonneg (y t)))) _

end Curvature.Optical.Bootstrap.GraphSource
