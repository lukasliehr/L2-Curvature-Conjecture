import Curvature.Graph.Heights.Translation.Comparison

/-!
# Strong convergence and a uniform bound through order two

The terms of first and second order that involve derivatives of
the cutoff vanish at least linearly with the translation parameter.
The constants are independent of the height.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

set_option backward.isDefEq.respectTransparency false

def changeSize (f : X → ℝ) (H : X → Hess) (h : X) :=
  P.Wsize (P.increment h f) (fderiv ℝ (P.increment h f)) (P.movedSecond h (fderiv ℝ f) H - H)

def changeCost :=
  (pullCost + 1) + (2 * (pullCost+1) + 1) +
    (4 * (pullCost+1) + 3 + ENNReal.ofReal P.Hη * pullCost)

theorem changeCost_finite : P.changeCost < ⊤ := by
  have ht := pullCost_finite.lt_top
  unfold changeCost
  finiteness

theorem error_uniform {V : Type*} [NormedAddCommGroup V] {v : X → V}
    (hh : P.small h) (hv : MemLp v 4 P.μ) {R : ℝ≥0∞}
    (hr : eLpNorm v 4 P.μ ≤ R) :
    eLpNorm (v ∘ P.move h - v) 4 P.μ ≤ (pullCost+1)*R := by
  obtain ⟨hm,hb⟩ := P.move_pull hh hv
  rw [add_mul,one_mul]
  exact (eLpNorm_sub_le hm.1 hv.1 (by norm_num)).trans
    (add_le_add (hb.trans (mul_le_mul_right hr _)) hr)

variable {f : X → ℝ} {H : X → Hess}
    (hc : ContDiffOn ℝ 1 f P.O) (hf : MemLp f 4 P.μ)
    (hA : MemLp (fderiv ℝ f) 4 P.μ) (hH : MemLp H 4 P.μ)
include hc hf hA hH

theorem changeSize_bound (hh : P.small h) (hn : ‖h‖ ≤ 1) :
    P.changeSize f H h ≤ P.changeCost * P.Wsize f (fderiv ℝ f) H := by
  let R := P.Wsize f (fderiv ℝ f) H
  have hv : eLpNorm f 4 P.μ ≤ R := le_self_add.trans le_self_add
  have ha : eLpNorm (fderiv ℝ f) 4 P.μ ≤ R := le_add_self.trans le_self_add
  have hb : eLpNorm H 4 P.μ ≤ R := le_add_self
  have hd : ‖h‖ * P.Dη ≤ 1 := hh.trans (by norm_num)
  have he : ‖h‖ * P.Hη ≤ P.Hη := mul_le_of_le_one_left P.Hη_nonneg hn
  have hd' := ENNReal.ofReal_le_ofReal hd
  rw [ENNReal.ofReal_one] at hd'
  have hu : ENNReal.ofReal (3*(‖h‖*P.Dη)) ≤ 3 :=
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 3) hd)).trans_eq
      (by norm_num)
  rw [changeCost,add_mul,add_mul]
  refine add_le_add (add_le_add (P.error_uniform hh hf hv) ((P.first_size hh hc hA).trans ?_))
    ((P.second_size hh hA hH).trans ?_)
  · rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_right (P.error_uniform hh hA ha) _) (mul_le_mul' hd' ha)
  · rw [add_mul,add_mul,mul_assoc,mul_assoc (ENNReal.ofReal _)]
    exact add_le_add (add_le_add (mul_le_mul_right (P.error_uniform (V := Hess) (v := H) hh hH hb) _)
      (mul_le_mul' hu hb)) (mul_le_mul' (ENNReal.ofReal_le_ofReal he) (mul_le_mul_right ha _))

theorem changeSize_tendsto : Tendsto (P.changeSize f H) (𝓝 0) (𝓝 0) := by
  have h₁ := ENNReal.tendsto_ofReal (scale_tendsto P.Dη)
  have h₂ := ENNReal.tendsto_ofReal ((scale_tendsto P.Dη).const_mul 3)
  have h₃ := ENNReal.tendsto_ofReal (scale_tendsto P.Hη)
  have ht := ((P.move_tendsto hf).add
    ((ENNReal.Tendsto.const_mul (a := 2) (P.move_tendsto (V := Slope) (f := fderiv ℝ f) hA) (.inr (by norm_num))).add
      (ENNReal.Tendsto.mul_const h₁ (.inr hA.2.ne)))).add
    (((ENNReal.Tendsto.const_mul (a := 4) (P.move_tendsto (V := Hess) (f := H) hH) (.inr (by norm_num))).add
      (ENNReal.Tendsto.mul_const h₂ (.inr hH.2.ne))).add
      (ENNReal.Tendsto.mul_const h₃ (.inr (ENNReal.mul_ne_top pullCost_finite hA.2.ne))))
  simp only [mul_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [P.small_nhds] with h hh
  exact add_le_add (add_le_add le_rfl (P.first_size hh hc hA)) (P.second_size hh hA hH)

end Curvature.Graph.Heights.Ball
