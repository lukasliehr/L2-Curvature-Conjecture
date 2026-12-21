import Curvature.Measure.Coarea.Transported

/-!
# Holding the time fixed in a transported chart

Proposition 30.23(iv) (`sc:coarea:null-measures`). The restriction
maps the original plane domain onto exactly that part of the actual
section lying inside the transported chart. Its inverse is smooth by
projection. The original inverse identity gives injectivity of its
differential, without requiring the section to be a Euclidean plane.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.TransportedChart
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {h : NullSetting (V := V) I g J t P j u}
    [IsManifold I ∞ M] {s : ℝ} {J' : Set ℝ} {W : Set Plane}
    (X : TransportedChart h s J' W)

local notation "R" => (𝓡∂ 3)
local notation "D" => 𝓘(ℝ,Plane)
local notation "B" => 𝓘(ℝ,ℝ × Plane)

variable (r : J)

theorem slice_range (hr : r.val ∈ J') {y : Plane} (hy : y ∈ W) :
    X.toFun (r.val,y) ∈ range (h.sectionToSheet r s) := by
  rw [h.sectionToSheet_range]
  exact X.time _ (by rw [X.source_eq]; exact ⟨hr,hy⟩)

theorem inverse_time {q : Sheet u s} (hq : q ∈ X.target) :
    (X.invFun q).1 = t q.val := by
  rw [← X.time _ (X.map_target' hq),X.right_inv' hq]

theorem insert_inverse {x : h.sectionDomain r s} (hx : h.sectionToSheet r s x ∈ X.target) :
    (r.val,(X.invFun (h.sectionToSheet r s x)).2) = X.invFun (h.sectionToSheet r s x) :=
  Prod.ext ((X.inverse_time hx).trans (h.toTemporalSlab.level r x.val)).symm rfl

variable (hr : r.val ∈ J') [Nonempty (h.sectionDomain r s)]

def sliceMap (hr : r.val ∈ J') : PartialEquiv Plane (h.sectionDomain r s) where
  source := W
  target := h.sectionToSheet r s ⁻¹' X.target
  toFun y := Function.invFun (h.sectionToSheet r s) (X.toFun (r.val,y))
  invFun x := (X.invFun (h.sectionToSheet r s x)).2
  map_source' y hy := by
    rw [mem_preimage,Function.invFun_eq (X.slice_range r hr hy)]
    exact X.map_source' (by rw [X.source_eq]; exact ⟨hr,hy⟩)
  map_target' x hx := by
    have H := X.map_target' hx
    rw [X.source_eq] at H
    exact H.2
  left_inv' y hy := by
    rw [Function.invFun_eq (X.slice_range r hr hy),
      X.left_inv' (show (r.val,y) ∈ X.source by rw [X.source_eq]; exact ⟨hr,hy⟩)]
  right_inv' x hx := by
    rw [X.insert_inverse r hx,X.right_inv' hx,Function.leftInverse_invFun
      (h.sectionToSheet_embedding r s).injective x]

theorem slice_apply {y : Plane} (hy : y ∈ W) :
    h.sectionToSheet r s ((X.sliceMap r hr).toFun y) = X.toFun (r.val,y) :=
  Function.invFun_eq (X.slice_range r hr hy)

theorem slice_open : IsOpen (X.sliceMap r hr).target :=
  X.target_open.preimage (h.sectionToSheet_embedding r s).continuous

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

theorem slice_inverse_smooth : letI := (h.embedded r s).charted
    ContMDiffOn D D ∞ (X.sliceMap r hr).invFun (X.sliceMap r hr).target := by
  letI := (h.embedded r s).charted
  letI := (h.atlas s).charted
  have hp : ContMDiff B D ∞ (Prod.snd : ℝ × Plane → Plane) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  exact hp.comp_contMDiffOn (X.smooth_inv.comp (h.sectionToSheet_smooth r s).contMDiffOn
    (fun _ hx => hx))

theorem slice_inverse_injective : letI := (h.embedded r s).charted
    ∀ x ∈ (X.sliceMap r hr).target, Function.Injective (mfderiv D D (X.sliceMap r hr).invFun x) := by
  letI := (h.embedded r s).charted
  letI := (h.atlas s).charted
  letI := (h.atlas s).manifold
  intro x hx v w hvw
  let Y := X.sliceMap r hr
  let A : Plane → ℝ × Plane := Prod.mk r.val
  have he : X.toFun ∘ A ∘ Y.invFun =ᶠ[𝓝 x] h.sectionToSheet r s := by
    filter_upwards [(X.slice_open r hr).mem_nhds hx] with z hz
    change X.toFun (r.val,(X.invFun (h.sectionToSheet r s z)).2) = _
    rw [X.insert_inverse r hz,X.right_inv' hz]
  have h₁ := ((X.slice_inverse_smooth r hr).contMDiffAt ((X.slice_open r hr).mem_nhds hx))
    |>.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt D B A (Y.invFun x) :=
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 A).contDiffAt.differentiableAt
      one_ne_zero |>.mdifferentiableAt
  have hy : A (Y.invFun x) ∈ X.source := by
    change (r.val,(X.invFun (h.sectionToSheet r s x)).2) ∈ X.source
    rw [X.insert_inverse r hx]
    exact X.map_target' hx
  have h₃ := (X.smooth.contMDiffAt (X.source_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have H := he.mfderiv_eq (I := D) (I' := R)
  rw [mfderiv_comp x h₃ (h₂.comp _ h₁),mfderiv_comp x h₂ h₁] at H
  apply h.sectionToSheet_injective r s x
  rw [← H]
  exact congrArg (mfderiv B R X.toFun (A (Y.invFun x))) (congrArg (mfderiv D B A (Y.invFun x)) hvw)

theorem slice_smooth : letI := (h.embedded r s).charted
    ContMDiffOn D D ∞ (X.sliceMap r hr).toFun W := by
  letI := (h.embedded r s).charted
  letI := (h.embedded r s).manifold
  exact SpacetimeChart.smooth_inverse (X.sliceMap r hr) (X.slice_open r hr)
    (X.slice_inverse_smooth r hr) (X.slice_inverse_injective r hr)

def sliceCoordinates (hr : r.val ∈ J') : letI := (h.embedded r s).charted
    MetricCoordinates D (h.sectionDomain r s) := by
  letI := (h.embedded r s).charted
  refine ⟨X.sliceMap r hr,?_,X.open_space.uniqueDiffOn,X.slice_open r hr,
    (X.slice_smooth r hr).of_le (by simp),(X.slice_inverse_smooth r hr).of_le (by simp)⟩
  letI : MeasurableSpace Plane := borel Plane
  letI : BorelSpace Plane := ⟨rfl⟩
  exact X.open_space.measurableSet

end Curvature.Coarea.TransportedChart
