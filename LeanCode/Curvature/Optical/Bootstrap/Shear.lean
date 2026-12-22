import Curvature.Optical.Bootstrap.Shear.Estimates

/-!
# Full second form with a trace-gradient remainder

Lemma `st:fd112-2:shear`. The real trace-free resolvent produces
full two-tensor lists whose columns satisfy the trace-free constraint.
Retain its primitive and time derivative, add the trace term to the
known error and use one operator on the expansion gradient for both
the bulk and Fourier estimates.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Shear

open Sharp (Cutoff)
open Heat (Profiles)
open Resolvent (Decomposes HasResult w_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s R : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

theorem result (hR : Decomposes A Resolvent.second R) :
    HasResult A (A.setting.list A.setting.χ) (A.setting.list A.w) (cost K₀ R) := by
  obtain ⟨T,ht,applyT⟩ := hR
  obtain ⟨P,G,d,ho⟩ := applyT (input A)
  refine ⟨P,G + traceError A,d,operator A T,ho.primitive,
    ho.error.add (traceError_borel A),ho.weak,ho.mem.add (traceError_mem A),
    w_mem A,full_equation A T (input A).last d G ho.equation,?_,estimates A ht ho⟩
  exact (operator_bound A ht.bounded).mono ((le_max_left _ _).trans (le_max_right _ _))

end Curvature.Optical.Bootstrap.Shear
