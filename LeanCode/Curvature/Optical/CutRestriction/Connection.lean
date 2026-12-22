import Curvature.Optical.CutRestriction.Patch
import Curvature.Optical.Cut.Basic

/-!
# The Levi-Civita connection on the affine cut chart

The insertion of the fixed time and level into the adapted chart
is affine. Thus its derivative is constant and the Koszul expression
of the induced metric is the ambient expression on the inserted
vectors. This proves the projection in `st:ff098-1:restriction`
without extending the eikonal equation off a time face.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

open NormalFoliation Atlas Chart CutAmbient

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "P" => 𝓘(ℝ,Plane)
local notation "Z" => ℝ × E

def cutMetric (C : CutLevel E M) (v : ℝ) (A : C.ChartAt) (p : C.level v) :
    Plane → Form Plane :=
  letI := (C.embedded v).charted
  coefficients (C.cutChart v A p) (C.γ v)

theorem cutMetric_regular (C : CutLevel E M) (v : ℝ) (A : C.ChartAt) (p : C.level v) :
    IsMetricOn (C.cutMetric v A p) (C.cutChart v A p).target := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  exact (C.riemannian v).toSmoothMetric.chart_metric (C.cutAtlas v A p)

variable {C : CutLevel E M} {t v : ℝ} {D : Box E} {A : C.ChartAt}
    {y : Plane} {p : C.level v} {s : Screen V}

namespace Patch

variable (H : C.Patch t A D)
include H

theorem in_target (p : C.level v) (hy : C.insert t v y ∈ D.W) :
    y ∈ (C.cutChart v A p).target := H.target hy.2

theorem pairing (p : C.level v) (hy : C.insert t v y ∈ D.W) (u w : Plane) :
    C.cutMetric v A p y u w = D.g (C.insert t v y) (C.vertical u) (C.vertical w) := by
  letI := (C.embedded v).charted
  have he : C.cutMetric v A p y = (A.slice v).induced C.h y :=
    (C.embedded v).induced_in_slice C.h (A.slice v) p (H.in_target p hy)
  rw [he,SliceChart.induced_apply,D.block.block _ hy,C.vertical_apply,C.vertical_apply]
  simp only [mul_zero,zero_add]
  exact (congrArg (fun G : Form E => G (C.split.symm (0,u)) (C.split.symm (0,w)))
    (H.metric _ hy.2)).symm

theorem pairing_deriv (p : C.level v) (hy : C.insert t v y ∈ D.W) (u w r : Plane) :
    fderiv ℝ (C.cutMetric v A p) y u w r =
      fderiv ℝ D.g (C.insert t v y) (C.vertical u) (C.vertical w) (C.vertical r) := by
  have hg := C.cutMetric_regular v A p
  have hd := ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds (H.in_target p hy))).differentiableAt
    (by simp)).hasFDerivAt
  have hD := ((D.block.ambient.smooth.contDiffAt (D.isOpen.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  have he : (fun x => C.cutMetric v A p x w r) =ᶠ[𝓝 y]
      fun x => D.g (C.insert t v x) (C.vertical w) (C.vertical r) :=
    by
      filter_upwards [(C.insert_smooth t v).continuous.continuousAt.preimage_mem_nhds
        (D.isOpen.mem_nhds hy)] with x hx using H.pairing p hx w r
  have h₁ := hasFDerivAt_eval (hasFDerivAt_eval hd w) r
  have h₂ := hasFDerivAt_eval (hasFDerivAt_eval (hD.comp y (C.has_insert t v y))
    (C.vertical w)) (C.vertical r)
  exact DFunLike.congr_fun (h₁.fderiv.symm.trans ((he.fderiv_eq (𝕜 := ℝ)).trans h₂.fderiv)) u

theorem christoffel_pair (p : C.level v) (hy : C.insert t v y ∈ D.W) (u w r : Plane) :
    C.cutMetric v A p y (christoffel (C.cutMetric v A p) y u w) r =
      D.g (C.insert t v y) (christoffel D.g (C.insert t v y) (C.vertical u) (C.vertical w))
        (C.vertical r) := by
  rw [(C.cutMetric_regular v A p).christoffel_lower (H.in_target p hy),
    D.block.ambient.christoffel_lower hy,H.pairing_deriv p hy,H.pairing_deriv p hy,
    H.pairing_deriv p hy]

end Patch

/-- The chart represents the optical screen at the cut point. The
ambient vector space V may already be the coordinate model. -/
structure Realization (C : CutLevel E M) (t : ℝ) (A : C.ChartAt) (D : Box E)
    {v : ℝ} {p : C.level v} {s : Screen V} (L : C.Lift p s) where
  patch : C.Patch t A D
  source : p.val ∈ A.chart.source
  mem : A.chart p.val ∈ D.Y
  linear : V ≃ₗ[ℝ] (ℝ × E)
  metric : ∀ w r, s.flat w r = D.g (t,A.chart p.val) (linear w) (linear r)
  lift : ∀ w, linear (L.e w).val = (0,differential A.smooth source (C.inclusion p w))

namespace Realization

variable {L : C.Lift p s} (R : C.Realization t A D L)

def π : Module.End ℝ (ℝ × E) :=
  R.linear.toLinearMap.comp (s.proj.comp R.linear.symm.toLinearMap)

theorem π_apply (w : Z) : R.π w = R.linear (s.proj (R.linear.symm w)) := rfl

theorem π_linear (w : V) : R.π (R.linear w) = R.linear (s.proj w) := by
  rw [π_apply,LinearEquiv.symm_apply_apply]

def frame : C.tangent p ≃L[ℝ] Plane :=
  letI := (C.embedded v).charted
  differential (C.cutAtlas v A p) R.source

theorem vertical_eq (u : C.tangent p) :
    C.vertical (R.frame u) = R.linear (L.e u).val := by
  rw [R.lift]
  exact (C.slice_inclusion v A p R.source u).symm

theorem lift_eq (u : Plane) :
    R.linear (L.e (R.frame.symm u)).val = C.vertical u := by
  rw [← R.vertical_eq,R.frame.apply_symm_apply]

theorem π_vertical (u : Plane) : R.π (C.vertical u) = C.vertical u := by
  rw [← R.lift_eq,π_linear,s.proj_eq (L.e _).property]

theorem π_range (w : Z) : ∃ u, R.π w = C.vertical u := by
  obtain ⟨x,hx⟩ := (L.range _).mpr (L.valid.proj_mem (R.linear.symm w))
  exact ⟨R.frame x,by rw [R.vertical_eq,hx,π_apply]⟩

theorem π_pair (w : Z) (u : Plane) :
    D.g (t,A.chart p.val) (R.π w) (C.vertical u) =
      D.g (t,A.chart p.val) w (C.vertical u) := by
  rw [π_apply,← R.lift_eq,← R.metric,s.proj_pair,R.metric,R.linear.apply_symm_apply]

include R in
theorem center : C.insert t v (C.cutChart v A p p) = (t,A.chart p.val) :=
  C.insert_chart t v A p R.source

include R in
theorem center_mem : C.insert t v (C.cutChart v A p p) ∈ D.W := by
  rw [R.center]
  exact ⟨R.patch.time,R.mem⟩

theorem projected_christoffel (u w : Plane) :
    R.π (christoffel D.g (t,A.chart p.val) (C.vertical u) (C.vertical w)) =
      C.vertical (christoffel (C.cutMetric v A p) (C.cutChart v A p p) u w) := by
  obtain ⟨a,ha⟩ := R.π_range (christoffel D.g (t,A.chart p.val) (C.vertical u) (C.vertical w))
  rw [ha]
  apply congrArg C.vertical
  apply ((C.cutMetric_regular v A p).invertible _ (R.patch.in_target p R.center_mem)).injective
  refine ContinuousLinearMap.ext fun r => ?_
  rw [R.patch.christoffel_pair p R.center_mem,R.patch.pairing p R.center_mem,R.center,← ha,R.π_pair]

end Realization
end Curvature.Optical.CutLevel
