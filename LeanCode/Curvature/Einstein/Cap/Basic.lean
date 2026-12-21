import Curvature.Geometry.MaximalSlab.Boundary
import Curvature.Geometry.InclusionScaling
import Curvature.Einstein.Spacetime

/-!
# Common labels for two spacelike boundary patches

In Proposition 27.26 (`st:einstein-b:cap-matching:same-side`) use
the first open set as the label manifold and compose the second
inclusion with the prescribed diffeomorphism. The normal need only
be specified pointwise at first. Its regularity follows separately.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

abbrev Half := EuclideanHalfSpace 4
abbrev Space := Sobolev.Domain 3

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

structure Face (N M : Type*) [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M] (ε : ℝ) where
  g : BilinearField R M
  j : N → M
  T : ∀ x : N, TangentSpace R (j x)
  o : DivCurl.TimeOrientation R g
  sign : ε = -1 ∨ ε = 1
  atlas : HasChartExtensions R R (id : M → M)
  metric : IsLorentzian R g
  vacuum : metric.toSmoothMetric.Vacuum
  embedding : Topology.IsEmbedding j
  smooth : ContMDiff S R ∞ j
  positive : ∀ p v, v ≠ 0 → 0 < inducedField S R j g p v v
  boundary : ∀ p, (R).IsBoundaryPoint (j p)
  relative : IsOpen ((Subtype.val : (R).boundary M → M) ⁻¹' range j)
  unit : ∀ p, g (j p) (T p) (T p) = -1
  normal : ∀ p v, g (j p) (T p) (mfderiv S R j p v) = 0
  future : ∀ p, o.future (j p) (T p)
  inward : ∀ p a, j p ∈ (extChartAt R a).source → 0 < ε * chartD R a (j p) (T p) 0

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

namespace Face

variable (A : Face N M ε)

def h : BilinearField S N := inducedField S R A.j A.g

def k : BilinearField S N :=
  Hypersurface.secondForm S R A.metric.toSmoothMetric A.j A.T

theorem immersion (p : N) : Function.Injective (mfderiv S R A.j p) := by
  intro u v he
  by_contra hn
  have hp := A.positive p (u-v) (sub_ne_zero.mpr hn)
  rw [inducedField_apply,map_sub,he,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

theorem first_zero (p : N) {a : M} (ha : A.j p ∈ (extChartAt R a).source) :
    extChartAt R a (A.j p) 0 = 0 :=
  (MaximalSlab.face_coordinate ha).mp (A.boundary p)

end Face

structure Compatible (A : Face N M ε) (B : Face N P ε) : Prop where
  metric : A.h = B.h
  second : A.k = B.k

def D (p : N) : Set Space :=
  {y | extChartAt S p p + y ∈ (extChartAt S p).target}

def label (p : N) (y : Space) : N :=
  (extChartAt S p).symm (extChartAt S p p + y)

theorem open_D (p : N) : IsOpen (D p) :=
  (isOpen_extChartAt_target _).preimage (continuous_const.add continuous_id)

theorem zero_mem_D (p : N) : 0 ∈ D p := by
  change extChartAt S p p + 0 ∈ (extChartAt S p).target
  rw [add_zero]
  exact mem_extChartAt_target p

@[simp] theorem label_zero (p : N) : label p 0 = p := by
  rw [label,add_zero,extChartAt_to_inv]

variable [IsManifold S ∞ N]

theorem label_smooth (p : N) : ContMDiffOn S S ∞ (label p) (D p) := by
  have hc : ContMDiff S S ∞ (fun y : Space => extChartAt S p p + y) :=
    (contDiff_const.add contDiff_id).contMDiff
  exact (contMDiffOn_extChartAt_symm p).comp hc.contMDiffOn fun _ hy => hy

theorem label_injective (p : N) {y : Space} (hy : y ∈ D p) :
    Function.Injective (mfderiv S S (label p) y) := by
  let f := fun q : N => extChartAt S p q - extChartAt S p p
  have he : f ∘ label p =ᶠ[𝓝 y] id := by
    filter_upwards [(open_D p).eventually_mem hy] with z hz
    change extChartAt S p ((extChartAt S p).symm _) - _ = z
    rw [(extChartAt S p).right_inv hz,add_sub_cancel_left]
  have hc : MDifferentiableAt S S (extChartAt S p) (label p y) :=
    mdifferentiableAt_extChartAt (by
      rw [← extChartAt_source S]
      exact (extChartAt S p).map_target hy)
  have hf : MDifferentiableAt S S f (label p y) := hc.sub mdifferentiableAt_const
  have hd := he.mfderiv_eq (I := S) (I' := S)
  rw [mfderiv_comp _ hf ((label_smooth p).contMDiffAt ((open_D p).mem_nhds hy)
    |>.mdifferentiableAt (by simp)),mfderiv_id] at hd
  exact Function.LeftInverse.injective (g := mfderiv S S f (label p y)) fun v =>
    DFunLike.congr_fun hd v

end Curvature.Einstein.Cap
