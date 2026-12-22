import Curvature.Measure.Coarea.FoliationChart
import Curvature.Optical.CutAmbient
import Curvature.Optical.ClosedData.Eikonal

/-!
# Regular level sets on a fixed optical slice

For `st:ff098-1:level`, first work intrinsically on the spatial
manifold. Only the free coordinate plane has a Euclidean model.
The open-set quantifiers allow the level to be empty.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Coarea

/-- The spatial part of an optical phase at one allowed time. -/
structure CutLevel (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] where
  dimension : finrank ℝ E = 3
  h : BilinearField 𝓘(ℝ,E) M
  metric : IsRiemannian 𝓘(ℝ,E) h
  W : Set M
  isOpen : IsOpen W
  U : M → ℝ
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ U W
  positive : ∀ x ∈ W, 0 < h x (gradient 𝓘(ℝ,E) h U x) (gradient 𝓘(ℝ,E) h U x)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)

namespace CutLevel

abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "P" => 𝓘(ℝ,Plane)
variable (C : CutLevel E M) {x : M}

def u := -C.U

def level (c : ℝ) : Set M := {x | x ∈ C.W ∧ C.u x = c}

def split : E ≃L[ℝ] ℝ × Plane := ContinuousLinearEquiv.ofFinrankEq
  (by rw [C.dimension,finrank_prod,finrank_self,finrank_euclideanSpace_fin])

abbrev ChartAt := AdaptedChart C.W C.u C.split

theorem u_smooth : ContMDiffOn S 𝓘(ℝ,ℝ) ∞ C.u C.W := C.smooth.neg

theorem regular (hx : x ∈ C.W) : Function.Surjective (mvfderiv S C.u x) := by
  intro r
  let v := gradient S C.h C.U x
  refine ⟨(-r / C.h x v v) • v,?_⟩
  rw [map_smul,smul_eq_mul,u,mvfderiv_neg,neg_apply,← C.metric.gradient_pairing,
    mul_neg,div_mul_cancel₀ _ (C.positive x hx).ne',neg_neg]

theorem adapted (hx : x ∈ C.W) : ∃ A : C.ChartAt, x ∈ A.chart.source :=
  adapted_chart C.split C.isOpen hx C.u_smooth (C.regular hx)

theorem embedded (c : ℝ) : IsEmbeddedSlice (V := E) ℝ Plane (C.level c) :=
  embedded_level C.split (by rw [finrank_euclideanSpace_fin]; decide)
    C.isOpen C.u_smooth (fun _ hx => C.regular hx) c

variable {c : ℝ}

abbrev tangent (q : C.level c) :=
  letI := (C.embedded c).charted
  TangentSpace P q

def inclusion (q : C.level c) : C.tangent q →L[ℝ] TangentSpace S q.val :=
  letI := (C.embedded c).charted
  mfderiv P S (Subtype.val : C.level c → M) q

theorem inclusion_injective (q : C.level c) : Function.Injective (C.inclusion q) :=
  (C.embedded c).inclusion_injective_deriv q

theorem tangent_iff (q : C.level c) (v : TangentSpace S q.val) :
    (∃ w, C.inclusion q w = v) ↔ mvfderiv S C.U q.val v = 0 := by
  obtain ⟨A,ha⟩ := C.adapted q.property.1
  refine (A.tangent_iff (C.embedded c) q ha v).trans ?_
  change mvfderiv S (-C.U) q.val v = 0 ↔ _
  rw [mvfderiv_neg,neg_apply,neg_eq_zero]

/-- Metric restricted by the actual differential of the subtype inclusion. -/
def γ (c : ℝ) : letI := (C.embedded c).charted; BilinearField P (C.level c) :=
  letI := (C.embedded c).charted
  inducedField P S (Subtype.val : C.level c → M) C.h

theorem riemannian (c : ℝ) : letI := (C.embedded c).charted
    IsRiemannian P (C.γ c) :=
  (C.embedded c).smooth_metric_of_positive C.metric

theorem γ_apply (q : C.level c) (v w : C.tangent q) :
    C.γ c q v w = C.h q.val (C.inclusion q v) (C.inclusion q w) := rfl

theorem tangent_dim (q : C.level c) : finrank ℝ (C.tangent q) = 2 := by
  letI := (C.embedded c).charted
  letI := (C.embedded c).manifold
  exact (tangent_finrank (I := P) q).trans finrank_euclideanSpace_fin

end CutLevel

namespace Negative

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (t : I)

def cutLevel : CutLevel E M where
  dimension := f.dimension
  h := a.h t
  metric := a.riemannian t t.property
  W := (fun x => (t,x)) ⁻¹' O
  isOpen := f.isOpen.preimage (continuous_const.prodMk continuous_id)
  U := fun x => f.U (t,x)
  smooth := f.smooth.comp (leaf_smooth t).contMDiffOn (mapsTo_preimage _ _)
  positive _ hx := Real.sqrt_pos.mp (f.length_pos hx)

/-- Inserting the time coordinate gives exactly the original section. -/
theorem cutLevel_eq (c : ℝ) :
    (fun x => (t,x)) '' (f.cutLevel t).level c = f.phase.sectionAt t c := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx.1,rfl,hx.2⟩
  · rintro ⟨ho,he,hu⟩
    obtain ⟨r,x⟩ := q
    change r = t at he
    subst r
    exact ⟨x,⟨ho,hu⟩,rfl⟩

end Negative

namespace ClosedData

variable {a c t : ℝ} (d : ClosedData a c E M) (ht : t ∈ Icc a c)

include ht in
theorem phase_slice_smooth :
    ContMDiffOn S 𝓘(ℝ,ℝ) ∞ (fun x => d.U (t,x)) ((fun x => (t,x)) ⁻¹' d.Ω) := by
  intro x hx
  let χ := chartAt E x
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hs : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨F,Q,ho,hm,hf,he⟩ := d.phase_ext χ hχ (t,x) ⟨mem ht,hx⟩ hs
  have hl : ContMDiffAt S 𝓘(ℝ,ℝ × E) ∞ (fun y => (t,χ y)) x :=
    ((contDiff_const (c := t)).prodMk (contDiff_id (E := E))).contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas hχ hs)
  have hc := (hf.contDiffAt (ho.mem_nhds hm)).contMDiffAt.comp x hl
  apply ContMDiffAt.contMDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [χ.open_source.mem_nhds hs,hl.continuousAt.preimage_mem_nhds
    (ho.mem_nhds hm)] with y hy hy'
  rw [Function.comp_apply,he ⟨mem ht,hy'⟩,scalar]
  simp only [χ.left_inv hy]

def cutLevel : CutLevel E M where
  dimension := d.interior.dimension
  h := d.ambient.h t
  metric := d.riemannian t ht
  W := (fun x => (t,x)) ⁻¹' d.Ω
  isOpen := d.isOpen.preimage (continuous_const.prodMk continuous_id)
  U := fun x => d.U (t,x)
  smooth := d.phase_slice_smooth ht
  positive _ hx := Real.sqrt_pos.mp (d.length_pos ⟨mem ht,hx⟩)

theorem cutLevel_eq (v : ℝ) :
    (fun x => (t,x)) '' (d.cutLevel ht).level v =
      {q ∈ d.domain | q.1 = t ∧ -d.U q = v} := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨mem ht,hx.1⟩,rfl,hx.2⟩
  · rintro ⟨h,he,hu⟩
    obtain ⟨r,x⟩ := q
    change r = t at he
    subst r
    exact ⟨x,⟨h.2,hu⟩,rfl⟩

end ClosedData
end Curvature.Optical
