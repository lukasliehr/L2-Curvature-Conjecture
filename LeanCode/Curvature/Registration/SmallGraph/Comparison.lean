import Curvature.Registration.SmallGraph.PhysicalFace
import Curvature.Registration.SmallGraph.Assembly
import Curvature.Registration.SmallGraph.Reference

/-!
# From a one-sided model face to the geometric isometry

For `st:fe001-1:graphs` take the label space to be the original
open terminal patch. In the compact set used for matching the radius
is four. The one-sided model face is parametrized by the same labels,
with its metric and second form computed in the two-sided reference.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "Target" => Einstein.X
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Half M]
    [TopologicalSpace N] [ChartedSpace X N]
    {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 T γ} {c : J}

open Metric
open Einstein.Cap (Compatible LocalMatch)

variable {e : OpenPartialHomeomorph (Leaf J t c) X}

def patch (e : OpenPartialHomeomorph (Leaf J t c) X) : Opens (Leaf J t c) :=
  ⟨e.source,e.open_source⟩

omit [T2Space M] [SecondCountableTopology M] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold I ∞ M] [ChartedSpace Half M] in
theorem patch_core (he : e.target = ball 0 5) :
    ∃ K : Set (patch e), IsCompact K ∧ K.Nonempty ∧
      ∀ x ∈ closedBall (0:X) 4, ∃ q ∈ K, q.val = e.symm x := by
  let U := closedBall (0:X) 4
  have hm : U ⊆ e.target := by rw [he]; exact closedBall_subset_ball (by norm_num)
  let q : U → patch e := fun x => ⟨e.symm x,e.map_target (hm x.property)⟩
  have hc : Continuous q := continuous_induced_rng.mpr
    (continuousOn_iff_continuous_restrict.mp (e.continuousOn_symm.mono hm))
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : Nonempty U := (nonempty_closedBall.mpr (by norm_num : (0:ℝ) ≤ 4)).to_subtype
  exact ⟨range q,isCompact_range hc,range_nonempty q,fun x hx =>
    ⟨q ⟨x,hx⟩,mem_range_self _,rfl⟩⟩

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace Half Q] [IsManifold I ∞ Q] [T2Space Q]
    {P : Type*} [TopologicalSpace P] [ChartedSpace Target P] [IsManifold D₄ ∞ P]
    [T2Space P] [SecondCountableTopology P] {R : Reference P}

theorem same_side_match (hs : h.Smooth) (hz : h.Vacuum) (ht : c.val = T)
    (he : e.target = ball 0 5)
    (h₁ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.g q =
      inducedField S I (inclusion J t c) g q)
    (h₂ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.k q = h.second c q)
    (B : Face (patch e) Q (-1)) (ι : Q → P)
    (hi : IsometryOn I D₄ B.g R.g univ ι) (hm : MapsTo ι univ R.y.source)
    (hf : ∀ p v, B.o.future p v → R.o.future (ι p) (mfderiv I D₄ ι p v))
    (hj : ∀ q, ι (B.j q) = R.zeroLevel (e q.val))
    (hn : ∀ q, mfderiv I D₄ ι (B.j q) (B.T q) = R.T (ι (B.j q)))
    (hh : ∀ q, B.h q = inducedField S D₄ (R.zeroLevel ∘ e) R.g q.val)
    (hk : ∀ q, B.k q = inducedField S D₄ (R.zeroLevel ∘ e) R.k q.val) :
    ∃ (W : Set M) (Φ : M → P), IsometryOn I D₄ g R.g W Φ ∧ MapsTo Φ W R.y.source ∧
      (∀ p ∈ W, ∀ v, h.orientation.future p v → R.o.future (Φ p) (mfderiv I D₄ Φ p v)) ∧
      (∀ x ∈ closedBall (0:X) 4, (e.symm x).val ∈ W) ∧
      (∀ q ∈ e.source, q.val ∈ W → Φ q.val = R.zeroLevel (e q) ∧
        mfderiv I D₄ Φ q.val (normal I g t q.val) = R.T (Φ q.val)) := by
  let A := physicalFace hs hz ht (patch e)
  have hc : Compatible A B :=
    ⟨funext fun q => (physicalFace_h hs hz ht _ q).trans
      ((h₁ q.val q.property).symm.trans (hh q).symm),
     funext fun q => (physicalFace_k hs hz ht _ q).trans
      ((h₂ q.val q.property).symm.trans (hk q).symm)⟩
  obtain ⟨K,hK,⟨q,hq⟩,hx⟩ := patch_core he
  obtain ⟨L⟩ := hc.matching hK
  obtain ⟨m,hl,hu,_,_⟩ := L.representative ⟨A.j q,L.left (mem_image_of_mem _ hq)⟩
  have hd (p) (hp : p ∈ m.source) : mfderiv I D₄ (ι ∘ m) p =
      (mfderiv I D₄ ι (m p)).comp (mfderiv I I m p) :=
    mfderiv_comp _ (hi.differentiable (mem_univ _)) (hl.isometry.differentiable hp)
  refine ⟨m.source,ι ∘ m,⟨m.open_source,hi.smooth.comp hl.isometry.smooth (mapsTo_univ _ _),
    ?_,?_⟩,fun _ _ => hm (mem_univ _),?_,?_,?_⟩
  · intro p hp a b ha hb
    have hu := mem_extChartAt_source («I» := I) (m p)
    obtain ⟨φ,U,hφ⟩ := hl.isometry.extensions p hp a (m p) ha hu
    obtain ⟨ψ,V,hψ⟩ := hi.extensions (m p) (mem_univ _) (m p) b hu hb
    exact ⟨_,_,hψ.comp hφ ha⟩
  · intro p hp v w
    rw [hd p hp]
    exact (hl.isometry.metric p hp v w).trans (hi.metric (m p) (mem_univ _) _ _)
  · intro p hp v hv
    rw [hd p hp]
    exact hf _ _ ((hl.future p hp v).mp hv)
  · intro x h
    obtain ⟨r,hr,hr'⟩ := hx x h
    rw [← hr',hu]
    exact L.left (mem_image_of_mem A.j hr)
  · intro r hr hm
    let x : patch e := ⟨r,hr⟩
    have he : m r.val = B.j x := hl.labels x hm
    have hh : mfderiv I I m r.val (normal I g t r.val) = B.T x := hl.normal x hm
    rw [hd _ hm]
    change ι (m r.val) = _ ∧ mfderiv I D₄ ι (m r.val)
      (mfderiv I I m r.val (normal I g t r.val)) = R.T (ι (m r.val))
    rw [hh,he]
    exact ⟨hj x,hn x⟩

end Curvature.Registration.SmallGraph
