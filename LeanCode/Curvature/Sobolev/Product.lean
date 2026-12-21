import Curvature.Sobolev.Product.Limit
import Curvature.Sobolev.Product.Constants

/-!
# Fourth-order products on the plane

Proposition `sc:fourier:product`. The two bounds hold for any
finite-dimensional real inner-product target, including the
one- and four-component lists. The product is identified
pointwise using the continuous representatives.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem point_limit {u : ℕ → 𝓢(X,E)} {f : H4 E}
    (hu : Tendsto (fun n => Hs.ofRealSchwartz 4 (u n)) atTop (𝓝 f)) (x : X) :
    Tendsto (fun n => u n x) atTop (𝓝 (Hs.realRepresentative f x)) := by
  let L := (BoundedContinuousFunction.evalCLM ℝ x).comp
    (Hs.representativeMap (E := E) four_gt)
  refine ((L.continuous.tendsto f).comp hu).congr' (.of_forall fun n => ?_)
  exact congrFun (represent four_gt (u n)) x

theorem product (f g : H4 E) :
    ∃ P : H4 ℝ,
      (∀ x, Hs.realRepresentative P x =
        ⟪Hs.realRepresentative f x,Hs.realRepresentative g x⟫_ℝ) ∧
      ‖P‖ ≤ uniform f * ‖g‖ + 15 * c 2 * ‖f‖ * third g ∧
      ‖P‖ ≤ 8 * C244 * ‖f‖ * ‖g‖ := by
  obtain ⟨u,hu⟩ := approx f
  obtain ⟨v,hv⟩ := approx g
  obtain ⟨P,hP⟩ := convergent hu hv
  have hc : Continuous (third (E := E)) :=
    ((Hs.lower (by norm_num : (3:ℝ) ≤ 4) (d := 2)
      (E := Complexified E)).continuous.comp continuous_subtype_val).norm
  have hl : Continuous (uniform (E := E)) :=
    (Hs.representativeMap four_gt).continuous.norm
  refine ⟨P,fun x => ?_,?_,?_⟩
  · exact tendsto_nhds_unique (point_limit hP x) ((point_limit hu x).inner (𝕜 := ℝ) (point_limit hv x))
  · exact le_of_tendsto_of_tendsto hP.norm
      ((((hl.tendsto f).comp hu).mul hv.norm).add
        ((hu.norm.const_mul (15*c 2)).mul ((hc.tendsto g).comp hv)))
      (.of_forall fun n => tame_schwartz (u n) (v n))
  · exact (le_of_tendsto_of_tendsto hP.norm ((hu.norm.const_mul (16*c 2)).mul hv.norm)
      (.of_forall fun n => full_schwartz (u n) (v n))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c_bound (norm_nonneg _))
        (norm_nonneg _))

def contraction (f g : H4 E) : H4 ℝ := (product f g).choose

theorem contraction_apply (f g : H4 E) (x : X) :
    Hs.realRepresentative (contraction f g) x =
      ⟪Hs.realRepresentative f x,Hs.realRepresentative g x⟫_ℝ :=
  (product f g).choose_spec.1 x

theorem contraction_bound (f g : H4 E) :
    ‖contraction f g‖ ≤ uniform f * ‖g‖ + 15 * c 2 * ‖f‖ * third g :=
  (product f g).choose_spec.2.1

theorem contraction_le (f g : H4 E) :
    ‖contraction f g‖ ≤ 8 * C244 * ‖f‖ * ‖g‖ :=
  (product f g).choose_spec.2.2

end Curvature.Sobolev.Product
