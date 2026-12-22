import Curvature.Optical.ShortNull.Surface.Space

/-!
# Surface charts in a slice and in the spacetime

Definition `st:short-null:setting` (3). A surface in an isometrically embedded manifold and its
image have the same charts, with the same metric on the plane, the same area and the same half
norm. Both real and complex interpolation norms are the intrinsic half norm up to `√c_{1/2}`.
With comparison constant one the half norm is the Fourier norm on the plane.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
attribute [local instance] InnerProductSpace.complexToReal

namespace Curvature.Optical.ShortNull
open Heat Heat.PlaneScalar Curvature.Interpolation
open Heat.Plane (Comparable X)

local notation "𝓟" => 𝓘(ℝ,X)

namespace SurfaceChart

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ N] {g : BilinearField I N} {P : Set N}
    {C : ℝ} {𝕂 : Type*} [RCLike 𝕂]

/-- The Euclidean normalization of the half norm. -/
theorem half_flat (S : SurfaceChart I g P 1) (f : N → 𝕂) : S.half f = flatHalf (f ∘ S.map) :=
  half_eq_flatHalf S.plane _

/-- The interpolation norm formed with the real classes only. -/
theorem real_pair_size [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    (S : SurfaceChart I g P C) (u : Lp ℝ 2 S.area) :
    (realForm S.plane).pair.size (1/2) (realEquiv S.plane (S.pull ℝ u)) ^ 2 =
      ENNReal.ofReal (c (1/2)) * S.half ⇑u ^ 2 := by
  rw [ShortNull.real_pair_size,← half_real]
  exact congrArg (fun a => ENNReal.ofReal (c (1/2)) * a ^ 2)
    (ShortNull.half_congr S.plane (S.plane.ae_iff.mp (S.pull_ae u)))

section Push

variable {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N'] [ChartedSpace H' N']
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ N'] {j : N' → N} {R : Set N'}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [FiniteDimensional ℝ E'] [IsManifold J ∞ N'] in
private theorem push_deriv (hj : ContMDiff J I ∞ j) {ψ : X → N'} (hψ : ContMDiff 𝓟 J ∞ ψ)
    (y v : X) : mfderiv 𝓟 I (j ∘ ψ) y v = mfderiv J I j (ψ y) (mfderiv 𝓟 J ψ y v) :=
  DFunLike.congr_fun (mfderiv_comp y (hj.mdifferentiable (by simp) _)
    (hψ.mdifferentiable (by simp) y)) v

/-- The chart of the image of a surface under an isometric embedding. -/
def push (S : SurfaceChart J (inducedField J I j g) R C) (hg : SmoothMetric I g)
    (hj : ContMDiff J I ∞ j) (he : Topology.IsEmbedding j) : SurfaceChart I g (j '' R) C where
  map := j ∘ S.map
  metric := hg
  one_le := S.one_le
  smooth := hj.comp S.smooth
  embedding := he.comp S.embedding
  range_eq := by rw [range_comp,S.range_eq]
  bounds y v := by
    rw [push_deriv hj S.smooth]
    exact S.bounds y v

variable (S : SurfaceChart J (inducedField J I j g) R C) (hg : SmoothMetric I g)
    (hj : ContMDiff J I ∞ j) (he : Topology.IsEmbedding j)

theorem push_map : (S.push hg hj he).map = j ∘ S.map := rfl

/-- The metric on the plane is the same. -/
theorem push_plane : (S.push hg hj he).plane = S.plane := by
  have h : (S.push hg hj he).plane.g = S.plane.g := by
    funext y
    ext u v
    exact congrArg₂ (fun a b => g (j (S.map y)) a b) (push_deriv hj S.smooth y u)
      (push_deriv hj S.smooth y v)
  generalize (S.push hg hj he).plane = P at h
  generalize S.plane = Q at h
  cases P
  cases Q
  cases h
  rfl

theorem push_half (f : N → 𝕂) : (S.push hg hj he).half f = S.half (f ∘ j) := by
  rw [half,half,push_plane]
  rfl

theorem push_area [MeasurableSpace N] [BorelSpace N] [MeasurableSpace N'] [BorelSpace N'] :
    (S.push hg hj he).area = S.area.map j := by
  rw [area,area,push_plane,Measure.map_map hj.continuous.measurable S.measurable_map]
  rfl

end Push

section Lift

variable {F Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace Q] [ChartedSpace F Q] [IsManifold 𝓘(ℝ,F) ∞ Q] {j : Q → N}
    (S : SurfaceChart I g P C) (hj : ContMDiff 𝓘(ℝ,F) I ∞ j) (he : Topology.IsEmbedding j)
    (hi : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,F) I j q)) (hP : P ⊆ range j)

include hj he hi hP in
/-- A chart of a surface contained in an isometrically embedded manifold comes from a chart in
that manifold. -/
theorem exists_pull (hm : SmoothMetric 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) I j g)) :
    ∃ T : SurfaceChart 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) I j g) (j ⁻¹' P) C, j ∘ T.map = S.map := by
  obtain ⟨ψ,hψ,h⟩ := exists_lift S.smooth hj he hi (S.range_eq.le.trans hP)
  have hc : j ∘ ψ = S.map := funext h
  refine ⟨{
    map := ψ
    metric := hm
    one_le := S.one_le
    smooth := hψ
    embedding := .of_comp hψ.continuous hj.continuous (hc ▸ S.embedding)
    range_eq := ?_
    bounds := fun y v => ?_ },hc⟩
  · ext q
    constructor
    · rintro ⟨y,rfl⟩
      change j (ψ y) ∈ P
      exact h y ▸ S.mem y
    · intro hq
      obtain ⟨y,hy⟩ := S.range_eq.ge hq
      exact ⟨y,he.injective ((h y).trans hy)⟩
  · have hd (v : X) : (mfderiv 𝓟 I (j ∘ ψ) y v : TangentSpace I (j (ψ y))) =
        mfderiv 𝓘(ℝ,F) I j (ψ y) (mfderiv 𝓟 𝓘(ℝ,F) ψ y v) :=
      DFunLike.congr_fun (mfderiv_comp y (hj.mdifferentiable (by simp) _)
        (hψ.mdifferentiable (by simp) y)) v
    have hb := S.bounds y v
    have hk : g (S.map y) (mfderiv 𝓟 I S.map y v) (mfderiv 𝓟 I S.map y v) =
        g ((j ∘ ψ) y) (mfderiv 𝓟 I (j ∘ ψ) y v) (mfderiv 𝓟 I (j ∘ ψ) y v) := by rw [hc]
    rw [hk] at hb
    rw [inducedField_apply,← hd]
    exact hb

/-- The chart in the embedded manifold. -/
def lift (hm : SmoothMetric 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) I j g)) :
    SurfaceChart 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) I j g) (j ⁻¹' P) C :=
  (S.exists_pull hj he hi hP hm).choose

variable (hm : SmoothMetric 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) I j g))

theorem lift_map : j ∘ (S.lift hj he hi hP hm).map = S.map :=
  (S.exists_pull hj he hi hP hm).choose_spec

theorem lift_plane : (S.lift hj he hi hP hm).plane = S.plane := by
  let T := (S.lift hj he hi hP hm).push S.metric hj he
  have h₁ : T.plane = (S.lift hj he hi hP hm).plane := push_plane ..
  have h₂ : T.map = S.map := S.lift_map hj he hi hP hm
  have h : T.plane.g = S.plane.g := by
    funext y
    ext u v
    rw [plane_apply,plane_apply,h₂]
  rw [← h₁]
  generalize T.plane = P at h
  generalize S.plane = Q at h
  cases P
  cases Q
  cases h
  rfl

/-- The half norm on the surface does not depend on the manifold that contains it. -/
theorem lift_half (f : N → 𝕂) : (S.lift hj he hi hP hm).half (f ∘ j) = S.half f := by
  rw [half,half,lift_plane,Function.comp_assoc,lift_map]

theorem lift_area [MeasurableSpace N] [BorelSpace N] [MeasurableSpace Q] [BorelSpace Q] :
    (S.lift hj he hi hP hm).area.map j = S.area := by
  rw [area,area,lift_plane,Measure.map_map hj.continuous.measurable
    (S.lift hj he hi hP hm).measurable_map,lift_map]

end Lift
end SurfaceChart
end Curvature.Optical.ShortNull
