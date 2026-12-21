import Curvature.Sobolev.RealSobolev
import Curvature.Weighted.WeakCalculus.Partial
import Curvature.Sharp.ClassicalWeak
import Curvature.Sharp.Frame.Basic

/-!
# Continuity of the real weak gradient

A single choice of weak gradient suffices for the limiting argument.
Use the exact Hilbert norm on each difference. The choice agrees
with the ordinary derivative for every smooth representative.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

namespace Physical
open Sobolev (Hs Gradient HasWeakGradient HasWeakDeriv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def grad (u : Hs.realSpace 1 2 E) : L2Class 2 (Gradient 2 E) :=
  (Hs.real_exists_gradient u).choose

theorem weak (u : Hs.realSpace 1 2 E) :
    HasWeakGradient ⊤ (Hs.realPhysical zero_le_one u) (grad u) :=
  (Hs.real_exists_gradient u).choose_spec

theorem difference (u v : Hs.realSpace 1 2 E) :
    HasWeakGradient ⊤ (Hs.realPhysical zero_le_one (u-v)) (grad u - grad v : L2Class 2 (Gradient 2 E)) := by
  refine ⟨(weak _).1,fun i => ?_⟩
  have hh := HasWeakDeriv.add ((weak u).2 i) (HasWeakDeriv.smul ((weak v).2 i) (-1))
  refine hh.congr (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (Hs.realPhysical zero_le_one u) (Hs.realPhysical zero_le_one v)]
      with x hx
    rw [hx,Pi.sub_apply,neg_one_smul,sub_eq_add_neg]
  · filter_upwards [Lp.coeFn_sub (grad u) (grad v)] with x hx
    rw [hx,Pi.sub_apply,PiLp.sub_apply,neg_one_smul,sub_eq_add_neg]

theorem continuous_grad : Continuous (grad (E := E)) := by
  refine (show LipschitzWith 1 (grad (E := E)) from lipschitzWith_iff_dist_le_mul.mpr ?_).continuous
  intro u v
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Hs.real_norm_one_sq (difference u v)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem classical {f : X → E} (hf : ContDiff ℝ ∞ f)
    {u : Hs.realSpace 1 2 E} (he : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f) :
    ∀ᵐ x ∂volume, ∀ i, grad u x i = fderiv ℝ f x (axis i) := by
  refine ae_all_iff.mpr fun i => ?_
  have hh := HasWeakDeriv.eq_of_source ((weak u).2 i)
    (classical_weak (Ω := ⊤) (hf.of_le (by simp)).contDiffOn i)
    (ae_restrict_of_ae he)
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hh
  exact hh

end Physical
end Curvature.Sharp.Frame
