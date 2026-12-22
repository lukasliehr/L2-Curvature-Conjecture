import Curvature.Dispersive.Phase.Slab
import Curvature.Optical.InducedConnection.Inclusion
import Curvature.Optical.ShortNull.Slab.Measure
import Curvature.Optical.ShortNull.Surface.Isometry

/-!
# The leaves of the clock

Definition `st:short-null:setting`, the leaves `Σ_τ = t⁻¹(τ)` with the induced metric `g(τ)` and
the Riemannian volume `μ_τ`. A leaf is realized by a smooth embedding of a three-manifold. The
sections `P_τ` of a short null slab are surfaces in the leaf, with the chart `Ψ(τ,·)` of the
same constant and the same area and half norm as in the spacetime.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "𝓥" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

/-- A realization of the leaf `Σ_τ` as a smoothly embedded three-manifold. -/
structure Leaf (I : ModelWithCorners ℝ E H) (t : M → ℝ) (τ : ℝ) (Q : Type*) [TopologicalSpace Q]
    [ChartedSpace E₃ Q] where
  map : Q → M
  smooth : ContMDiff 𝓥 I ∞ map
  embedding : Topology.IsEmbedding map
  immersion : ∀ q, Function.Injective (mfderiv 𝓥 I map q)
  range_eq : range map = t ⁻¹' {τ}

namespace Leaf

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {τ : ℝ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace E₃ Q] [IsManifold 𝓥 ∞ Q]
    (L : Leaf I t τ Q)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold 𝓥 ∞ Q] in
theorem level (q : Q) : t (L.map q) = τ := L.range_eq.le (mem_range_self q)

/-- The induced metric `g(τ)`. -/
def metric (g : BilinearField I M) : BilinearField 𝓥 Q := inducedField 𝓥 I L.map g

omit [IsManifold 𝓥 ∞ Q] in
/-- The leaf is tangent to the kernel of dt. -/
theorem tangent (A : Ambient I g t) (q : Q) (v : TangentSpace 𝓥 q) :
    mvfderiv I t (L.map q) (mfderiv 𝓥 I L.map q v) = 0 := by
  have h : t ∘ L.map = fun _ => τ := funext L.level
  have hc := mfderiv_comp q ((Coarea.scalar_contMDiff A.clock).mdifferentiable (by simp) _)
    ((L.smooth.mdifferentiable (by simp)) q)
  rw [h,mfderiv_const] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The leaves are spacelike, so the induced metric is Riemannian. -/
theorem riemannian (A : Ambient I g t) : IsRiemannian 𝓥 (L.metric g) :=
  InducedConnection.induced_metric A.metric.toSmoothMetric L.smooth fun q u hu =>
    A.leaf_positive _ (L.tangent A q u) ((map_ne_zero_iff _ (L.immersion q)).mpr hu)

/-- The Riemannian volume `μ_τ`. -/
def volume (A : Ambient I g t) [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] :
    Measure Q := (L.riemannian A).volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Two realizations of a leaf differ by an isometry. -/
theorem exists_isometry {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace E₃ Q']
    [IsManifold 𝓥 ∞ Q'] (L' : Leaf I t τ Q') : ∃ φ : Diffeomorph 𝓥 𝓥 Q Q' ∞,
      (∀ q, L'.map (φ q) = L.map q) ∧ inducedField 𝓥 𝓥 φ (L'.metric g) = L.metric g := by
  obtain ⟨φ,hφ⟩ := exists_reparam L.smooth L.embedding L.immersion L'.smooth L'.embedding
    L'.immersion (L.range_eq.trans L'.range_eq.symm)
  refine ⟨φ,hφ,funext fun q => ?_⟩
  have hc : L'.map ∘ φ = L.map := funext hφ
  have hd := mfderiv_comp q (L'.smooth.mdifferentiable (by simp) _)
    (φ.contMDiff.mdifferentiable (by simp) q)
  have h (w : TangentSpace 𝓥 q) : (mfderiv 𝓥 I (L'.map ∘ φ) q w : TangentSpace I (L'.map (φ q))) =
      mfderiv 𝓥 I L'.map (φ q) (mfderiv 𝓥 𝓥 φ q w) := DFunLike.congr_fun hd w
  ext u v
  change g (L'.map (φ q)) (mfderiv 𝓥 I L'.map (φ q) (mfderiv 𝓥 𝓥 φ q u))
      (mfderiv 𝓥 I L'.map (φ q) (mfderiv 𝓥 𝓥 φ q v)) =
    g (L.map q) (mfderiv 𝓥 I L.map q u) (mfderiv 𝓥 I L.map q v)
  rw [← h,← h,← hc]
  rfl

section Section

variable {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) (hτ : τ ∈ Icc t₀ t₁)

omit [IsManifold 𝓥 ∞ Q] in
theorem cross_subset : S.cross τ ⊆ range L.map := by
  rw [L.range_eq]
  exact inter_subset_right

/-- The chart `Ψ(τ,·)` as a surface chart of `P_τ` in the leaf `Σ_τ` with the metric `g(τ)`. -/
def sectionChart : SurfaceChart 𝓥 (L.metric g) (L.map ⁻¹' S.cross τ) C :=
  (S.chart hτ).lift L.smooth L.embedding L.immersion (L.cross_subset S)
    (L.riemannian S.ambient).toSmoothMetric

theorem sectionChart_map (y : X) : L.map ((L.sectionChart S hτ).map y) = S.Ψ (τ,y) :=
  congrFun ((S.chart hτ).lift_map L.smooth L.embedding L.immersion (L.cross_subset S)
    (L.riemannian S.ambient).toSmoothMetric) y

/-- The half norm on `P_τ` may be taken in the leaf or in the spacetime. -/
theorem sectionChart_half {𝕂 : Type*} [RCLike 𝕂] (f : M → 𝕂) :
    (L.sectionChart S hτ).half (f ∘ L.map) = (S.chart hτ).half f :=
  (S.chart hτ).lift_half ..

/-- The area of `P_τ` in the leaf is the area in the spacetime. -/
theorem sectionChart_area [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Q] [BorelSpace Q] :
    (L.sectionChart S hτ).area.map L.map = S.areaAt τ :=
  ((S.chart hτ).lift_area ..).trans (S.areaAt_eq hτ).symm

end Section
end Leaf

section TimeSlab

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {o : DivCurl.TimeOrientation I g}

/-- A time slab over an interval is an ambient slab. -/
theorem Ambient.ofTimeSlab {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : Dispersive.TimeSlab (V := V) I g J t P j o) : Ambient I g t :=
  ⟨h.dimension,h.atlas,h.metric,h.smooth_clock,h.timelike⟩

/-- The orientation of the time slab is the one for which the unit normal is future directed. -/
theorem Ambient.ofTimeSlab_future {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : Dispersive.TimeSlab (V := V) I g J t P j o) {p : M} (v : TangentSpace I p) :
    o.future p v ↔ (Ambient.ofTimeSlab h).orientation.future p v :=
  (Ambient.ofTimeSlab h).orientation_unique p v (h.normal_future p)

/-- The leaves of a time slab. -/
def Leaf.ofTimeSlab {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace E₃ (P r)]
    {j : ∀ r, P r → M} (h : Dispersive.TimeSlab (V := E₃) I g J t P j o) (r : J) :
    Leaf I t r (P r) :=
  ⟨j r,h.smooth r,h.embedding r,h.immersion r,h.levels r⟩

end TimeSlab
end Curvature.Optical.ShortNull
