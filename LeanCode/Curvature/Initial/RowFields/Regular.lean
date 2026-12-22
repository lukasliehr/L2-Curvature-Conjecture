import Curvature.Initial.RowFields.Eval
import Curvature.Initial.RowRegular

/-!
# Borel representatives with compact spatial support

Take both angular factors over the whole sphere before restricting
to a cap. The boundedness constants are qualitative for this step
and are not used in the quantitative norm estimates.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowFields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

namespace Regular
variable {P : Pair} {f : Sphere → Ambient → ℂ}
    (h : Regular P f)

include h

theorem slice (w : Sphere) : Continuous (f w) :=
  h.continuous.comp (continuous_const.prodMk continuous_id)

theorem compact (w : Sphere) : HasCompactSupport (f w) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 P.G.R₀)
    fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun he => hx (h.zero w x he))

theorem measurable : Measurable (Function.uncurry f) := h.continuous.measurable

theorem bounded : Bounds.Bounded (fun z => f z.2 z.1) := by
  refine ⟨(h.continuous.comp continuous_swap).measurable,?_⟩
  have hc := (isCompact_univ (X := Sphere)).prod (isCompact_closedBall (0:Ambient) P.G.R₀)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨max 0 A,le_max_left ..,fun z => ?_⟩
  rcases le_or_gt ‖z.1‖ P.G.R₀ with he|he
  · exact (hA z.swap ⟨trivial,mem_closedBall_zero_iff.mpr he⟩).trans (le_max_right ..)
  rw [h.zero _ _ he,norm_zero]
  exact le_max_left ..

end Regular

variable (P : Pair)

theorem regular_scaled (s : Side) (a : Low) : Regular P (scaled P s a) :=
  ⟨continuous_const.mul (RowRegular.low P s a).continuous,fun w x hx => by
    rw [scaled,(RowRegular.low P s a).zero w x hx,mul_zero]⟩

theorem regular_increment (a : Low) : Regular P (increment P a) :=
  ⟨(regular_scaled P left a).continuous.sub (RowRegular.frozen P a).continuous,
    fun w x hx => by
      rw [increment,Pi.sub_apply,(regular_scaled P left a).zero _ _ hx,
        (RowRegular.frozen P a).zero w x hx,sub_zero]⟩

theorem low_bounded (s : Side) (a : Low) :
    Bounds.Bounded (fun z => low P s a z.2 z.1) := (RowRegular.low P s a).bounded

theorem high_bounded (s : Side) (a : High) :
    Bounds.Bounded (fun z => high P s a z.2 z.1) := (RowRegular.high P s a).bounded

theorem frozen_bounded (a : Low) :
    Bounds.Bounded (fun z => frozen P a z.1) := (RowRegular.frozen P a).bounded

end Curvature.Initial.RowFields
