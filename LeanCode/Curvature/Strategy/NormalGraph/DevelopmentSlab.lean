import Curvature.Registration.Physical.Smooth
import Curvature.Restart.GraphSlab.Levels
import Curvature.Strategy.NormalGraph.Collars
import Curvature.Strategy.NormalGraph.Geometry
import Curvature.Strategy.Slab

/-!
# A normalized closed development is a maximal slab

Lemma `st:fd039-1:development-slab` and the first paragraph of `st:fm039-2:reference-collars`. A
smooth development over `[0,T]` has the fields of a maximal slab with left endpoint zero. The
uniqueness of normal products makes its parametrization smooth jointly in the time and the labels,
with a smooth inverse, at the caps too.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X)
open NormalLapse.Product (G)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u v

section Slab

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{v}} {J : Time.Forward} {g : BilinearField A₄ M} {t : M → ℝ} {ι : D.M → M}
    {F : ℝ × D.M → M} [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)] {T : ℝ}
    (d : Development D A₄ J g t ι F) (hd : d.Smooth) (hJ : J.carrier = Icc 0 T)

include d hJ in
/-- The clock of the development and the initial metric give a physical slab. -/
theorem development_physical : Registration.Physical A₄ g J.toDomain t F 0 T D.g :=
  ⟨hJ,d.space,d.cauchy,d.product,D.metric,D.complete⟩

include hd hJ in
/-- The parametrization of a smooth development over `[0,T]` is a smooth normal product. -/
theorem development_product : NormalLapse.Product (V := X) A₄ g J.toDomain t F :=
  ((development_physical d hJ).smooth_of_clock hd).1

include hd hJ in
/-- A smooth development over `[0,T]` is a maximal slab for the time orientation of its clock. -/
theorem development_maximal : MaximalSlab g J.toDomain t 0 T d.space.slab.orientation where
  interval := hJ
  atlas := (development_product d hd hJ).atlas
  metric := d.space.slab.metric
  vacuum := d.vacuum
  clock := hd
  onto := d.space.onto
  timelike := d.space.slab.timelike
  past := d.space.slab.negative_gradient_future
  level s := ⟨d.space.slab.smooth s,d.space.slab.slice_metric s,d.complete s,d.maximal s,
    d.asymptotic s⟩
  cauchy s U γ hγ := by simpa only [sub_left_inj] using d.cauchy s s.property U γ hγ
  curve p := by
    obtain ⟨γ,hp,_,hc,hv⟩ := d.product.normal_line p
    exact ⟨γ,hp,hc,hv⟩

/-- **Lemma** `st:fd039-1:development-slab`. A smooth normalized maximal development over `[0,T]`
is a maximal slab whose normal product is the given parametrization. The inverse is the pair of
the clock and the label map, and both maps are smooth at the caps too. The pullbacks at time zero
are the initial data, and the flow of the slab keeps the labels. The label manifold is arbitrary
and `T ≤ 1` is not used. -/
theorem development_slab :
    NormalLapse.Product (V := X) A₄ g J.toDomain t F ∧
    (Temporal.SmoothInverse A₄ t d.product.label ∧ ContMDiff A₄ S₃ ∞ d.product.label ∧
      (∀ (s : J) x, t (F (s,x)) = s ∧ d.product.label (F (s,x)) = x) ∧
      ∀ p, F (t p,d.product.label p) = p) ∧
    (G A₄ g F 0 = D.g ∧ d.product.second d.space 0 = D.k ∧
      inducedField S₃ S₃ d.initialMap
        (inducedField S₃ A₄ (inclusion J.toDomain t ⟨0,J.zero⟩) g) = D.g ∧
      inducedField S₃ S₃ d.initialMap (d.space.spacelike ⟨0,J.zero⟩).k = D.k) ∧
    ∀ (s r : J) (p : Leaf J.toDomain t s),
      ((development_maximal d hd hJ).flow s r p).val = F (r,d.product.label p.val) := by
  have P := development_product d hd hJ
  have hv (p : M) : t p ∈ J.carrier := (development_maximal d hd hJ).values p
  have hl (p : M) : F (t p,d.product.label p) = p :=
    congrArg Subtype.val (d.product.map_label ⟨t p,hv p⟩ ⟨p,rfl⟩)
  refine ⟨P,⟨(label_smooth (development_maximal d hd hJ) P).1,
    (label_smooth (development_maximal d hd hJ) P).2,
    fun s x => ⟨d.product.level s s.property x,d.product.label_map s x⟩,hl⟩,
    ⟨d.initial_metric,d.initial_second,d.initial_pullback.1,d.initial_pullback.2⟩,
    fun s r p => ?_⟩
  refine (development_maximal d hd hJ).flow_unique (γ := fun u => F (u,d.product.label p.val)) s p
    ?_ (d.product.path_regular _) (fun _ hu => d.product.path_velocity hu _) r
  have h := hl p.val
  rwa [p.property] at h

end Slab

end Curvature.Strategy.NormalGraph
