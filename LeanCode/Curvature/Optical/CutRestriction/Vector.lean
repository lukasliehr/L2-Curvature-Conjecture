import Curvature.Optical.CutRestriction.Models

/-!
# Extensions, brackets and projected differentiation on an optical cut

The ambient extensions are arbitrary on either side of the cut.
Agreement on the cut is enough for all tangent differentiations.
The bracket is tangent even before applying the projection.
-/

open Filter Set Module Manifold IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

open NormalFoliation Atlas Chart CutAmbient

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "P" => 𝓘(ℝ,Plane)
local notation "Z" => ℝ × E

variable {C : CutLevel E M} {t v : ℝ} {D : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s}

def vector (C : CutLevel E M) {v : ℝ} (A : C.ChartAt) (p : C.level v)
    (X : C.TangentField v) : Plane → Plane :=
  letI := (C.embedded v).charted
  vectorCoords (C.cutChart v A p) X

def Extends (C : CutLevel E M) (t : ℝ) (A : C.ChartAt) {v : ℝ} (p : C.level v)
    (Y : C.TangentField v) (F : Z → Z) : Prop :=
  F ∘ C.insert t v =ᶠ[𝓝 (C.cutChart v A p p)] C.vertical ∘ C.vector A p Y

def Smooth (C : CutLevel E M) {v : ℝ} (Y : C.TangentField v) (W : Set (C.level v)) : Prop :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  SmoothOn Y W

def bracket (C : CutLevel E M) {v : ℝ} (X Y : C.TangentField v) : C.TangentField v :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  mlieBracket P X Y

namespace Realization

variable (R : C.Realization t A D L) {X Y : C.TangentField v} {W : Set (C.level v)}

theorem vector_eq (X : C.TangentField v) :
    C.vector A p X (C.cutChart v A p p) = R.frame (X p) := by
  letI := (C.embedded v).charted
  exact vectorCoords_apply (C.cutAtlas v A p) R.source X

theorem vector_smooth (ho : IsOpen W) (hY : C.Smooth Y W) :
    ContDiffOn ℝ ∞ (C.vector A p Y)
      ((C.cutChart v A p).target ∩ (C.cutChart v A p).symm ⁻¹' W) := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  exact vectorCoords_regularOn (C.cutAtlas v A p) (by simp) ho hY

include R in
theorem extension (B : C.Coordinates D) (hz : (t,A.chart p.val) ∈ B.chart.source)
    (ho : IsOpen W) (hp : p ∈ W) (hY : C.Smooth Y W) :
    ∃ (O : Set Z) (F : Z → Z), IsOpen O ∧ (t,A.chart p.val) ∈ O ∧ O ⊆ B.chart.source ∧
      ContDiffOn ℝ ∞ F O ∧ C.Extends t A p Y F ∧
      ∀ z ∈ O, (F z).1 = 0 ∧ fderiv ℝ D.U z (F z) = 0 := by
  let φ := C.cutChart v A p
  let U := φ.target ∩ φ.symm ⁻¹' W
  have hφ : p ∈ φ.source := R.source
  have hu : φ p ∈ U := ⟨φ.map_source hφ,by rwa [mem_preimage,φ.left_inv hφ]⟩
  have hm : C.free (t,A.chart p.val) ∈ U := hu
  refine ⟨B.chart.source ∩ C.free ⁻¹' U,B.extend (C.vector A p Y),
    B.chart.open_source.inter ((φ.isOpen_inter_preimage_symm ho).preimage C.free_smooth.continuous),
    ⟨hz,hm⟩,inter_subset_left,B.extend_smooth (vector_smooth (A := A) (p := p) ho hY),?_,
    fun _ h => B.extend_tangent _ h.1⟩
  have he : C.insert t v (φ p) ∈ B.chart.source := R.center.symm ▸ hz
  unfold Extends
  filter_upwards [(C.insert_smooth t v).continuous.continuousAt.preimage_mem_nhds
    (B.chart.open_source.mem_nhds he)] with y hy using B.extend_eq R.patch _ hy

theorem extended_value {F : ℝ × E → ℝ × E} (he : C.Extends t A p Y F) :
    F (t,A.chart p.val) = R.linear (L.e (Y p)).val := by
  have h := Filter.EventuallyEq.eq_of_nhds he
  rw [Function.comp_apply,Function.comp_apply,R.center,R.vector_eq,R.vertical_eq] at h
  exact h

include R in
theorem extended_derivative {F : ℝ × E → ℝ × E} (ho : IsOpen W) (hp : p ∈ W) (hY : C.Smooth Y W)
    (hd : DifferentiableAt ℝ F (t,A.chart p.val)) (he : C.Extends t A p Y F)
    (u : Plane) :
    fderiv ℝ F (t,A.chart p.val) (C.vertical u) =
      C.vertical (fderiv ℝ (C.vector A p Y) (C.cutChart v A p p) u) := by
  let φ := C.cutChart v A p
  have hφ : p ∈ φ.source := R.source
  have hu : φ p ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨φ.map_source hφ,by rwa [mem_preimage,φ.left_inv hφ]⟩
  have hy := ((vector_smooth (A := A) (p := p) ho hY).contDiffAt
    ((φ.isOpen_inter_preimage_symm ho).mem_nhds hu)).differentiableAt (by simp)
  have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) he
  have hd' : DifferentiableAt ℝ F (C.insert t v (C.cutChart v A p p)) := by rwa [R.center]
  rw [(hd'.hasFDerivAt.comp _ (C.has_insert t v _)).fderiv,
    (C.vertical.hasFDerivAt.comp _ hy.hasFDerivAt).fderiv,R.center] at h
  exact DFunLike.congr_fun h u

theorem bracket_eq {F G : ℝ × E → ℝ × E} (ho : IsOpen W) (hp : p ∈ W) (hX : C.Smooth X W) (hY : C.Smooth Y W)
    (hdF : DifferentiableAt ℝ F (t,A.chart p.val)) (heF : C.Extends t A p X F)
    (hdG : DifferentiableAt ℝ G (t,A.chart p.val)) (heG : C.Extends t A p Y G) :
    lieBracket ℝ F G (t,A.chart p.val) =
      R.linear (L.e (C.bracket X Y p)).val := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  have he := chart_bracket (C.cutAtlas v A p) (show p ∈ (C.cutChart v A p).source from R.source)
    ((ContMDiffOn.contMDiffAt hX (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((ContMDiffOn.contMDiffAt hY (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  change R.frame (C.bracket X Y p) =
    fderiv ℝ (C.vector A p Y) _ (C.vector A p X _) -
    fderiv ℝ (C.vector A p X) _ (C.vector A p Y _) at he
  rw [R.vector_eq,R.vector_eq] at he
  rw [lieBracket_eq]
  dsimp only
  rw [R.extended_value heF,R.extended_value heG,← R.vertical_eq,
    ← R.vertical_eq,← R.vertical_eq,he,map_sub,R.extended_derivative ho hp hY hdG heG,
    R.extended_derivative ho hp hX hdF heF]

/-- Every ambient representative agreeing locally with Y on the cut gives
the same projected derivative, namely the Levi-Civita derivative of Y. -/
theorem projected_connection {F : ℝ × E → ℝ × E} (ho : IsOpen W) (hp : p ∈ W) (hY : C.Smooth Y W)
    (hd : DifferentiableAt ℝ F (t,A.chart p.val)) (he : C.Extends t A p Y F)
    (X : C.TangentField v) :
    let z := (t,A.chart p.val)
    let w := R.linear (L.e (X p)).val
    R.π (fderiv ℝ F z w + christoffel D.g z w (F z)) =
      R.linear (L.e (C.connection X Y p)).val := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  have h := (C.riemannian v).cov_inChart (C.cutAtlas v A p)
    (show p ∈ (C.cutChart v A p).source from R.source)
    ((ContMDiffOn.contMDiffAt hY (ho.mem_nhds hp)).mdifferentiableAt (by simp)) X
  change C.vector A p (C.connection X Y) (C.cutChart v A p p) =
    vectorDeriv (christoffel (C.cutMetric v A p)) (C.vector A p X)
      (C.vector A p Y) (C.cutChart v A p p) at h
  rw [vectorDeriv,R.vector_eq,R.vector_eq,R.vector_eq] at h
  dsimp only
  rw [R.extended_value he,← R.vertical_eq,← R.vertical_eq,← R.vertical_eq,
    R.extended_derivative ho hp hY hd he,map_add,R.π_vertical,R.projected_christoffel,h,
    map_add]

end Realization
end Curvature.Optical.CutLevel
