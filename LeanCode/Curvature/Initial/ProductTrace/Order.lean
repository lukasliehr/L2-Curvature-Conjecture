import Curvature.Initial.ProductTrace.Fields
import Curvature.Initial.ProductTrace.Quadratic
import Curvature.Sharp.Setting.Slices.Graph
import Curvature.Sobolev.RealSobolev

/-!
# The order-one identity on almost all slices

For `st:initial-dyadic:trace`, use the graph of the weak gradient.
Real data are mapped isometrically into the complex target, including
the gradient and time derivative. Real values at each individual time
then recover a continuous path in the closed real subspace.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ProductTrace
open Sobolev (L2Class Hs Gradient HasWeakGradient embedL2 embedGradientL2 Complexified)
open Fourier.TimeSlices (length Represents interval_integrable)
open Sharp.SlabGraph (graph inverseLinear member inverse_norm)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {q : ℝ → ℝ}
    {v w : ℝ → L2Class 2 E}

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance 50] InnerProductSpace.complexToReal

theorem order_one {V : L2Class 2 E} {G : L2Class 2 (Gradient 2 E)}
    (h : HasWeakGradient ⊤ V G) :
    ∃ u : Hs 1 2 E, Hs.physical zero_le_one u = V ∧ ‖u‖^2 = ‖V‖^2 + ‖G‖^2 := by
  let z : graph E := ⟨(V,G),h⟩
  exact ⟨inverseLinear z,(member z).choose_spec,inverse_norm z⟩

theorem complex_energy (h : Fields a b v w q) : Energy a b v w q := by
  refine ⟨h.path,h.time,h.finite,?_⟩
  filter_upwards [h.space] with r hr
  obtain ⟨G,hG,he⟩ := hr
  obtain ⟨u,hu,hu'⟩ := order_one hG
  exact ⟨u,hu,by rw [hu',he]⟩

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_fields (h : Fields a b v w q) :
    Fields a b (fun t => embedL2 (v t)) (fun t => embedL2 (w t)) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨⟨embedL2.continuous.comp_continuousOn h.path.continuous,EventuallyEq.rfl,?_⟩,
    embedL2.integrable_comp h.time,h.finite,?_⟩
  · intro s hs t ht
    rw [← map_sub,h.path.increment s hs t ht,
      embedL2.intervalIntegral_comp_comm (interval_integrable h.time hs ht)]
  filter_upwards [h.space] with r hr
  obtain ⟨G,hG,he⟩ := hr
  exact ⟨embedGradientL2 G,hG.embed,by rw [Sobolev.norm_embedL2,
    Sobolev.norm_embedGradientL2,Sobolev.norm_embedL2,he]⟩

theorem real_trace (h : Fields a b v w q) (hab : 1 ≤ b-a) :
    ∃ z : C(Icc a b,Hs.realSpace (1/2) 2 E), ∀ t : Icc a b,
      Hs.realPhysical (by norm_num) (z t) = v t ∧ ‖z t‖^2 ≤ 2 * ∫ r, q r ∂length a b := by
  obtain ⟨u,hu,hu'⟩ := (complex_energy (real_fields h)).trace hab
  have hm (t : Icc a b) : u t ∈ Hs.realSpace (1/2) 2 E := by
    apply (Hs.mem_realSpace_iff_physical (by norm_num) _).mpr
    rw [(hu' t t.property).1]
    filter_upwards [Sobolev.embedL2_ae (v t)] with y hy
    exact ⟨v t y,hy.symm⟩
  let z : C(Icc a b,Hs.realSpace (1/2) 2 E) :=
    ⟨fun t => ⟨u t,hm t⟩,hu.restrict.subtype_mk hm⟩
  refine ⟨z,fun t => ⟨Sobolev.embedL2_injective ?_,(hu' t t.property).2⟩⟩
  exact (Hs.embedL2_realPhysical _ (z t)).trans (hu' t t.property).1

end Real
end Curvature.Initial.ProductTrace
