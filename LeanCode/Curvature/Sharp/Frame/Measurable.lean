import Curvature.Sharp.Frame.Components
import Curvature.Sharp.Frame.Density.Leaf

/-!
# Measurable tensor components and extended order-zero bounds

The estimates hold for arbitrary fields, even when either side
has infinite norm. The change of components preserves Borel
measurability in both directions.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {p q : ℕ}

private theorem measurable_change {e b : X → Basis₂}
    (h₁ : ∀ i j, ContDiff ℝ ∞ (fun x => Tensor.transition (b x) (e x) i j))
    (h₂ : ∀ i j, ContDiff ℝ ∞ (fun x => Tensor.transition (e x) (b x) i j))
    {F : X → Tensor X p q}
    (hF : ∀ I J, Measurable (fun x => Tensor.components (b x) p q (F x) (I,J)))
    (I : Word p) (J : Word q) :
    Measurable (fun x => Tensor.components (e x) p q (F x) (I,J)) := by
  simp_rw [fun x => Tensor.components_transition (b x) (e x) (F x) I J]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((Finset.measurable_fun_prod _ fun a _ => (h₁ (I a) (i a)).continuous.measurable).mul
      (Finset.measurable_fun_prod _ fun a _ => (h₂ (j a) (J a)).continuous.measurable)).mul (hF i j)

theorem borel_iff (F : X → Tensor X p q) : Borel F ↔ Measurable (L.list F) := by
  constructor
  · intro h
    have hm : Measurable (fun x => (L.list F x).ofLp) :=
      measurable_pi_lambda _ fun w =>
        measurable_change (b := fun _ => basis) (e := L.e) L.coframe_smooth L.frame_smooth h
          ((words p q).symm w).1 ((words p q).symm w).2
    exact (WithLp.measurable_toLp 2 _).comp hm
  · intro h
    apply measurable_change (e := fun _ => basis) (b := L.e) L.frame_smooth L.coframe_smooth
    intro I J
    have hh : Measurable (fun x => L.list F x (Fin.append I J)) :=
      (measurable_pi_apply _).comp ((WithLp.measurable_ofLp 2 _).comp h)
    simp only [list,components_append] at hh
    exact hh

theorem zero_bounds (F : X → Tensor X p q) :
    ENNReal.ofReal ((√K)⁻¹) * eLpNorm (fun x => Tensor.metricNorm (L.flat x) (F x)) 2 L.P.μ ≤
      eLpNorm (L.list F) 2 volume ∧
    eLpNorm (L.list F) 2 volume ≤
      ENNReal.ofReal (√K) * eLpNorm (fun x => Tensor.metricNorm (L.flat x) (F x)) 2 L.P.μ := by
  have he : (fun x => Tensor.metricNorm (L.flat x) (F x)) = fun x => ‖L.list F x‖ :=
    funext fun x => L.length_eq x (F x)
  rw [he,eLpNorm_norm]
  obtain ⟨hl,hu⟩ := leaf_two L.P (L.list F)
  refine ⟨?_,hu⟩
  have hK := Real.sqrt_pos.mpr L.P.pos
  have hh := mul_le_mul_right hl (ENNReal.ofReal ((√K)⁻¹))
  rw [← mul_assoc,ENNReal.ofReal_inv_of_pos hK,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top,one_mul] at hh
  rwa [ENNReal.ofReal_inv_of_pos hK]

end Leaf
end Curvature.Sharp.Frame
