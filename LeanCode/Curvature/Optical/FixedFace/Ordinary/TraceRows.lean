import Curvature.Optical.FixedFace.Ordinary.SectionRows

/-!
# The section gradient of χ and of its trace

For `st:first-optical:fixed-ordinary:energy`. The projected connection is metric, so the trace
commutes with it. In screen components `d_Pτ` is the trace of `∇_Pχ` and
`∇_Pχ = ∇_Pχ̂ + (d_Pτ)⊗γ/2`.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Projection
open scoped NormalFoliation

local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)
local notation "β₀" => Module.finBasis ℝ (ℝ × ChartSpace)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (q : Interior B)
  {f : Fin 2 → ChartSpace} (hf : ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f)

local notation "𝔭" => slabPoint q

include hf

/-- The differential of the trace is the trace of the section gradient. -/
theorem row_trace_gradient (i : Fin 2) : B.dx C.tau 𝔭 (f i) =
    ∑ l, C.nablaP (fun y => two (C.nullForm y)) 𝔭 (0,f i) ![f l,f l] := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  let Z : TangentField (ℝ × ChartSpace) (Interior B) := fun _ => ((0,f i) : ChartPoint)
  have h := C.signed.screen.act_trace (C.signed.phase.isForm_chi β₀) (mem_univ q) Z
  rw [C.signed.screen.trace_sum (mem_univ q) he] at h
  have h₁ : Curvature.act Z (C.signed.screen.trace C.signed.chi) q =
      fderivWithin ℝ C.tau (Lapse.slab S) 𝔭 (0,f i) :=
    interior_act C.tau_smooth C.signed_tau q rfl
  refine h₁.symm.trans (h.trans (Finset.sum_congr rfl fun l _ => ?_))
  rw [hb]
  exact C.two_on_pair q hf (C.signed.phase.isForm_chi β₀) C.chi_represents C.nullForm_smooth
    (Z' := fun _ => (0,f i)) (fun _ => rfl) l l

/-- The section gradient of χ in terms of its trace free part. -/
theorem row_gradient (i j l : Fin 2) :
    C.nablaP (fun y => two (C.nullForm y)) 𝔭 (0,f i) ![f j,f l] =
      C.nablaP (fun y => two (C.shearHat y)) 𝔭 (0,f i) ![f j,f l] +
        B.dx C.tau 𝔭 (f i) / 2 * (if j = l then 1 else 0) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  let Z : TangentField (ℝ × ChartSpace) (Interior B) := fun _ => ((0,f i) : ChartPoint)
  have hF := C.signed.phase.isForm_chi β₀
  have h := C.signed.screen.derivative_traceFree hF (mem_univ q) Z
  have h₁ := C.signed.screen.traceFree_apply C.signed.dimension_four
    (C.signed.screen.derivative β₀ Z C.signed.chi) (e j) (e l)
  have h₂ := C.signed.screen.act_trace hF (mem_univ q) Z
  have h₃ : Curvature.act Z (C.signed.screen.trace C.signed.chi) q =
      fderivWithin ℝ C.tau (Lapse.slab S) 𝔭 (0,f i) :=
    interior_act C.tau_smooth C.signed_tau q rfl
  have hg : (C.signed.screen.fibre q).gamma (e j) (e l) = if j = l then 1 else 0 := he j l
  rw [← h,← h₂,h₃,hg,hb,hb] at h₁
  have h₄ := C.two_on_pair q hf hF C.chi_represents C.nullForm_smooth
    (Z' := fun _ => (0,f i)) (fun _ => rfl) j l
  have h₅ := C.two_on_pair q hf (C.signed.phase.isForm_chiHat β₀) C.chiHat_represents
    C.shearHat_smooth (Z' := fun _ => (0,f i)) (fun _ => rfl) j l
  rw [← h₄,← h₅]
  exact eq_add_of_sub_eq h₁.symm

end Curvature.Optical.FixedFace.Charts
