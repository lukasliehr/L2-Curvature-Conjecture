import Curvature.Geometry.Ambient
import Curvature.Harmonic.SmallCarrier.Model

/-!
# A manifold on another carrier

For `cont:copy`. Transport the topology and each member of the atlas along
a bijection of the carriers. In corresponding preferred charts the bijection
is the identity, also at the boundary. Its differential is therefore the
identity of the model space.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal.Carrier

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M]

/-- The carrier `N` with the structure of `M` transported along `e`. -/
def Copy (_e : N ≃ M) : Type _ := N

variable (e : N ≃ M)

instance : TopologicalSpace (Copy e) := TopologicalSpace.induced e inferInstance

/-- The homeomorphism back to the original carrier. -/
def back : Copy e ≃ₜ M := by
  exact Equiv.toHomeomorphOfIsInducing (X := Copy e) e ⟨rfl⟩

@[simp] theorem back_apply_symm (p : M) : back e ((back e).symm p) = p :=
  (back e).apply_symm_apply p

@[simp] theorem back_symm_apply (p : Copy e) : (back e).symm (back e p) = p :=
  (back e).symm_apply_apply p

instance [T2Space M] : T2Space (Copy e) := (back e).isEmbedding.t2Space

instance [SecondCountableTopology M] : SecondCountableTopology (Copy e) :=
  (back e).isEmbedding.secondCountableTopology

private theorem transition (χ ξ : OpenPartialHomeomorph M H) :
    ((back e).transOpenPartialHomeomorph χ).symm.trans
      ((back e).transOpenPartialHomeomorph ξ) = χ.symm.trans ξ := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change ξ (back e ((back e).symm (χ.symm x))) = ξ (χ.symm x)
    rw [back_apply_symm]
  · intro x
    change χ (back e ((back e).symm (ξ.symm x))) = χ (ξ.symm x)
    rw [back_apply_symm]
  · ext x
    change (x ∈ χ.target ∧ back e ((back e).symm (χ.symm x)) ∈ ξ.source) ↔
      (x ∈ χ.target ∧ χ.symm x ∈ ξ.source)
    rw [back_apply_symm]

variable [ChartedSpace H M]

instance : ChartedSpace H (Copy e) where
  atlas := (back e).transOpenPartialHomeomorph '' atlas H M
  chartAt p := (back e).transOpenPartialHomeomorph (chartAt H (back e p))
  mem_chart_source p := mem_chart_source H (back e p)
  chart_mem_atlas p := ⟨_,chart_mem_atlas H (back e p),rfl⟩

variable {I : ModelWithCorners ℝ E H}

instance [IsManifold I ∞ M] : IsManifold I ∞ (Copy e) := by
  haveI : HasGroupoid (Copy e) (contDiffGroupoid ∞ I) := by
    constructor
    rintro _ _ ⟨χ,hχ,rfl⟩ ⟨ξ,hξ,rfl⟩
    rw [transition]
    exact HasGroupoid.compatible hχ hξ
  exact IsManifold.mk' _ _ _

theorem ext_apply (a x : Copy e) : extChartAt I a x = extChartAt I (back e a) (back e x) := rfl

theorem ext_symm (a : Copy e) (y : E) :
    (extChartAt I a).symm y = (back e).symm ((extChartAt I (back e a)).symm y) := rfl

theorem ext_source (a x : Copy e) :
    x ∈ (extChartAt I a).source ↔ back e x ∈ (extChartAt I (back e a)).source := by
  rw [extChartAt_source,extChartAt_source]
  exact Iff.rfl

theorem ext_target (a : Copy e) : (extChartAt I a).target = (extChartAt I (back e a)).target := by
  rw [extChartAt_target,extChartAt_target]
  rfl

theorem interior_iff (p : Copy e) : I.IsInteriorPoint p ↔ I.IsInteriorPoint (back e p) := Iff.rfl

theorem boundary_iff (p : Copy e) :
    p ∈ I.boundary (Copy e) ↔ back e p ∈ I.boundary M := Iff.rfl

variable [IsManifold I ∞ M]

theorem back_smooth : ContMDiff I I ∞ (back e) := by
  intro p
  refine (contMDiffAt_iff_target_of_mem_source (mem_chart_source H (back e p))).mpr
    ⟨(back e).continuous.continuousAt,?_⟩
  exact contMDiffAt_extChartAt («I» := I) (x := p)

theorem symm_smooth : ContMDiff I I ∞ (back e).symm := by
  intro q
  obtain ⟨p,rfl⟩ := (back e).surjective q
  have hp : (back e).symm (back e p) ∈ (chartAt H p).source := by
    rw [back_symm_apply]
    exact mem_chart_source H p
  refine (contMDiffAt_iff_target_of_mem_source hp).mpr ⟨(back e).symm.continuous.continuousAt,?_⟩
  have he : (extChartAt I p : Copy e → E) ∘ (back e).symm = extChartAt I (back e p) := by
    funext y
    rw [Function.comp_apply,ext_apply,back_apply_symm]
  rw [he]
  exact contMDiffAt_extChartAt

/-- The diffeomorphism to the original manifold. -/
def diffeo : Copy e ≃ₘ^∞⟮I,I⟯ M := ⟨(back e).toEquiv,back_smooth e,symm_smooth e⟩

@[simp] theorem diffeo_apply (p : Copy e) : diffeo (I := I) e p = back e p := rfl

@[simp] theorem diffeo_symm_apply (p : M) : (diffeo (I := I) e).symm p = (back e).symm p := rfl

theorem invertible (p : Copy e) : (mfderiv I I (back e) p).IsInvertible :=
  ⟨(diffeo (I := I) e).mfderivToContinuousLinearEquiv (by simp) p,rfl⟩

variable (h : HasChartExtensions I I (id : M → M))
include h

omit [IsManifold I ∞ M] in
theorem extensions : HasChartExtensions I I (back e) := by
  intro p a b ha hb
  obtain ⟨f,W,R⟩ := h (back e p) (back e a) b ((ext_source e a p).mp ha) hb
  exact ⟨f,W,R.isOpen,R.mem,R.smooth,fun z hz hW => R.mapsTo _ ((ext_source e a z).mp hz) hW,
    fun z hz hW => R.agrees _ ((ext_source e a z).mp hz) hW⟩

omit [IsManifold I ∞ M] in
theorem extensions_symm : HasChartExtensions I I (back e).symm := by
  intro p a b ha hb
  have hb' : p ∈ (extChartAt I (back e b)).source := by
    simpa only [back_apply_symm] using (ext_source e b _).mp hb
  obtain ⟨f,W,R⟩ := h p a (back e b) ha hb'
  refine ⟨f,W,R.isOpen,R.mem,R.smooth,fun z hz hW => (ext_source e b _).mpr ?_,fun z hz hW => ?_⟩
  · rw [back_apply_symm]
    exact R.mapsTo z hz hW
  · rw [ext_apply,back_apply_symm]
    exact R.agrees z hz hW

omit [IsManifold I ∞ M] in
theorem extensions_id : HasChartExtensions I I (id : Copy e → Copy e) := by
  intro p a b ha hb
  obtain ⟨f,W,R⟩ := h (back e p) (back e a) (back e b) ((ext_source e a p).mp ha)
    ((ext_source e b p).mp hb)
  exact ⟨f,W,R.isOpen,R.mem,R.smooth,fun z hz hW => (ext_source e b z).mpr
    (R.mapsTo _ ((ext_source e a z).mp hz) hW),
    fun z hz hW => R.agrees _ ((ext_source e a z).mp hz) hW⟩

end Curvature.Terminal.Carrier
