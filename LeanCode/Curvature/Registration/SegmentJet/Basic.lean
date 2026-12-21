import Curvature.Geometry.Ambient

/-!
# Local isometry germs and equality of first jets

For `st:registration:common-vacuum:segment-jet`, smoothness includes
the local extension condition at the faces. The differential acts on
all ambient tangent vectors. At a common image point the two tangent
targets agree, as recorded by the first conjunct of `SameJet`.
-/

open Filter Module Set IsManifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

variable {E F H K M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace P] [ChartedSpace H M] [ChartedSpace K P]

structure IsometryOn (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (g : BilinearField I M) (h : BilinearField J P) (A : Set M) (f : M → P) : Prop where
  openSet : IsOpen A
  smooth : ContMDiffOn I J ∞ f A
  extensions : ∀ p ∈ A, ∀ a b,
    p ∈ (extChartAt I a).source → f p ∈ (extChartAt J b).source →
      ∃ φ W, ChartRepresentative I J f a b p φ W
  metric : ∀ p ∈ A, ∀ u v,
    g p u v = h (f p) (mfderiv I J f p u) (mfderiv I J f p v)

def SameJet (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (f f' : M → P) (p : M) : Prop :=
  f p = f' p ∧ mfderiv I J f p = mfderiv I J f' p

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J P} {A B : Set M} {f f' : M → P} {p : M}

theorem sameJet_of_germ (he : f =ᶠ[𝓝 p] f') : SameJet I J f f' p :=
  ⟨he.eq_of_nhds,he.mfderiv_eq⟩

namespace IsometryOn

theorem restrict (hf : IsometryOn I J g h A f) (ho : IsOpen B) (hs : B ⊆ A) :
    IsometryOn I J g h B f :=
  ⟨ho,hf.smooth.mono hs,fun p hp => hf.extensions p (hs hp),fun p hp => hf.metric p (hs hp)⟩

theorem differentiable (hf : IsometryOn I J g h A f) (hp : p ∈ A) :
    MDifferentiableAt I J f p :=
  (hf.smooth.contMDiffAt (hf.openSet.mem_nhds hp)).mdifferentiableAt (by simp)

theorem congr (hf : IsometryOn I J g h A f) (he : EqOn f f' A) :
    IsometryOn I J g h A f' := by
  refine ⟨hf.openSet,hf.smooth.congr he.symm,?_,?_⟩
  · intro p hp a b ha hb
    obtain ⟨φ,W,R⟩ := hf.extensions p hp a b ha (by rwa [he hp])
    let X := extChartAt I a
    have hu := (continuousOn_extChartAt_symm a (X p) (X.map_source ha)).preimage_mem_nhdsWithin
      (hf.openSet.mem_nhds (show X.symm (X p) ∈ A by rwa [X.left_inv ha]))
    obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
    obtain ⟨V,hv,hvo,hm⟩ := mem_nhds_iff.mp hU
    have hx {z} (hz : z ∈ X.source) (hV : X z ∈ V) : z ∈ A := by
      have hh : X.symm (X z) ∈ A := hsub ⟨hv hV,X.map_source hz⟩
      rwa [X.left_inv hz] at hh
    refine ⟨φ,W ∩ V,R.isOpen.inter hvo,⟨R.mem,hm⟩,R.smooth.mono inter_subset_left,?_,?_⟩
    · intro z hz hV
      rw [← he (hx hz hV.2)]
      exact R.mapsTo z hz hV.1
    · intro z hz hV
      rw [← he (hx hz hV.2)]
      exact R.agrees z hz hV.1
  · intro p hp u v
    have he' := he.eventuallyEq_of_mem (hf.openSet.mem_nhds hp)
    rw [← he'.mfderiv_eq (I := I) (I' := J),← he hp]
    exact hf.metric p hp u v

end IsometryOn
end Curvature.Registration
