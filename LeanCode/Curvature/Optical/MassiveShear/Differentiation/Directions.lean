import Curvature.Optical.MassiveShear.Differentiation.Evaluate

/-!
# Derivatives of represented orbits

For `st:a19-massive-shear:differentiation`. A derivative of an orbit in any direction of the
parameters and of the displacement is again represented, by the classical derivative. Hence every
classical derivative is bounded in the plane and square integrable, locally uniformly in the
parameters and uniformly on the paths.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class axis)

variable {J Q W : Type} [TopologicalSpace J] [CompactSpace J] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {O : Set Q} {U : Q × X → C(J,L2Class 2 W)} {F : Q × X → C(J,W)}

namespace Represents

theorem slice_continuous (h : Represents O U F) (hO : IsOpen O) {q : Q} (hq : q ∈ O) (t : J) :
    Continuous fun y => F (q,y) t := by
  have h₁ : ContinuousOn F (O ×ˢ univ) := h.smooth.continuousOn
  have h₂ : Continuous fun y : X => F (q,y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact ((h₁ (q,y) ⟨hq,mem_univ _⟩).continuousAt ((hO.prod isOpen_univ).mem_nhds
      ⟨hq,mem_univ _⟩)).comp (by fun_prop : Continuous fun y : X => (q,y)).continuousAt
  exact (ContinuousMap.evalCLM ℝ t).continuous.comp h₂

/-- The continuous representative is unique. -/
theorem unique {G : Q × X → C(J,W)} (h : Represents O U F) (h' : Represents O U G) (hO : IsOpen O)
    {q : Q} (hq : q ∈ O) (y : X) : F (q,y) = G (q,y) := by
  refine ContinuousMap.ext fun t => ?_
  exact congrFun ((Continuous.ae_eq_iff_eq volume (h.slice_continuous hO hq t)
    (h'.slice_continuous hO hq t)).mp ((h.ae q hq t).symm.trans (h'.ae q hq t))) y

/-- The derivative of the orbit is represented by the derivative of the values. -/
theorem dir [CompleteSpace W] (h : Represents O U F) (hO : IsOpen O) (m : Q × X) :
    Represents O (dir m U) (dir m F) := by
  have hs : ContDiffOn ℝ ∞ (Differentiation.dir m F) (O ×ˢ univ) :=
    (h.smooth.fderiv_of_isOpen (hO.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
  have ha (q : Q) (hq : q ∈ O) (t : J) : ⇑(Differentiation.dir m U (q,0) t) =ᵐ[volume]
      fun y => Differentiation.dir m F (q,y) t := by
    have h₁ := line_deriv (hO.prod isOpen_univ) h.orbit.smooth (p := (q,(0 : X)))
      ⟨hq,mem_univ _⟩ m t
    refine ae_derivative (φ := fun s y => F ((q,y) + s • m) t) h₁ ?_ (.of_forall fun y =>
      line_deriv (hO.prod isOpen_univ) h.smooth ⟨hq,mem_univ _⟩ m t)
    filter_upwards [near hO hq m.1] with s hs
    change ⇑(U (q + s • m.1,0 + s • m.2) t) =ᵐ[volume] fun y => F (q + s • m.1,y + s • m.2) t
    rw [zero_add]
    exact h.ae_shift hs _ t
  have hv := exists_of (h.orbit.dir hO m) hO
  refine ⟨h.orbit.dir hO m,hs,ha,fun q hq => ?_⟩
  obtain ⟨C,hC⟩ := hv.bounded q hq
  refine ⟨C,fun t y => ?_⟩
  have h₁ : Continuous fun y => Differentiation.dir m F (q,y) t := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (ContinuousMap.evalCLM ℝ t).continuous.continuousAt.comp
      (((hs.continuousOn (q,y) ⟨hq,mem_univ _⟩).continuousAt ((hO.prod isOpen_univ).mem_nhds
        ⟨hq,mem_univ _⟩)).comp (by fun_prop : Continuous fun y : X => (q,y)).continuousAt)
  have h₂ := congrFun ((Continuous.ae_eq_iff_eq volume h₁ (hv.slice_continuous hO hq t)).mp
    ((ha q hq t).symm.trans (hv.ae q hq t))) y
  exact (congrArg norm h₂).trans_le (hC t y)

/-- The values are square integrable, with the norm of the orbit. -/
theorem memLp (h : Represents O U F) {q : Q} (hq : q ∈ O) (t : J) :
    MemLp (fun y => F (q,y) t) 2 volume ∧
      eLpNorm (fun y => F (q,y) t) 2 volume ≤ ENNReal.ofReal ‖U (q,0)‖ := by
  refine ⟨(memLp_congr_ae (h.ae q hq t)).mp (Lp.memLp _),?_⟩
  rw [← eLpNorm_congr_ae (h.ae q hq t),← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((U (q,0)).norm_coe_le_norm t)

/-- The derivative in the plane at a fixed parameter and time. -/
theorem hasFDerivAt (h : Represents O U F) (hO : IsOpen O) {q : Q} (hq : q ∈ O) (y : X) (t : J) :
    HasFDerivAt (fun y => F (q,y) t) ((ContinuousMap.evalCLM ℝ t).comp
      ((fderiv ℝ F (q,y)).comp (ContinuousLinearMap.inr ℝ Q X))) y := by
  have h₁ := ((h.smooth.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩ :
    O ×ˢ univ ∈ 𝓝 (q,y))).differentiableAt (by simp)).hasFDerivAt
  exact (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp y (h₁.comp y (hasFDerivAt_prodMk_right q y))

theorem fderiv_right (h : Represents O U F) (hO : IsOpen O) {q : Q} (hq : q ∈ O) (y : X) (t : J)
    (w : X) : fderiv ℝ (fun y => F (q,y) t) y w = Differentiation.dir (0,w) F (q,y) t := by
  rw [(h.hasFDerivAt hO hq y t).fderiv]
  rfl

end Represents

end Curvature.Optical.MassiveShear.Differentiation
