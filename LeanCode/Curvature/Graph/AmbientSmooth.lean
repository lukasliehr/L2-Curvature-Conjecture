import Curvature.Measure.Coarea.Boundary
import Curvature.Geometry.Time.Charts

/-!
# Ambient smooth germs on arbitrary subsets

Lemma `st:xb-030:ambient-smooth` and the time-chart application in
`st:graph-b:background` (29). The extension itself need not map its
whole neighbourhood into the target set. Agreement is required on
the actual source, including any newly created faces.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A A' : Set E} {B B' : Set F} {C : Set G} {f : E → F} {g : F → G}

structure AmbientSmooth (A : Set E) (B : Set F) (f : E → F) : Prop where
  maps : MapsTo f A B
  extendsAt : ∀ x ∈ A, Coarea.ExtendsAt ∞ A x f

namespace AmbientSmooth

theorem of_contDiff (h : ContDiff ℝ ∞ f) (hm : MapsTo f A B) : AmbientSmooth A B f :=
  ⟨hm,fun _ _ => ⟨f,univ,isOpen_univ,mem_univ _,h.contDiffOn,eqOn_refl _ _⟩⟩

theorem comp (hg : AmbientSmooth B C g) (hf : AmbientSmooth A B f) :
    AmbientSmooth A C (g ∘ f) := by
  refine ⟨hg.maps.comp hf.maps,?_⟩
  intro x hx
  obtain ⟨u,U,ho,hm,hu,he⟩ := hf.extendsAt x hx
  obtain ⟨v,V,hv,hv',hv'',he'⟩ := hg.extendsAt _ (hf.maps hx)
  refine ⟨v ∘ u,U ∩ u ⁻¹' V,hu.continuousOn.isOpen_inter_preimage ho hv,⟨hm,?_⟩,
    hv''.comp (hu.mono inter_subset_left) inter_subset_right,?_⟩
  · rw [mem_preimage,he ⟨hx,hm⟩]
    exact hv'
  · rintro y ⟨hy,hy',hy''⟩
    rw [Function.comp_apply,he' ⟨by rw [he ⟨hy,hy'⟩]; exact hf.maps hy,hy''⟩,he ⟨hy,hy'⟩]
    rfl

theorem restrict (hf : AmbientSmooth A B f) (ha : A' ⊆ A) (_hb : B' ⊆ B)
    (hm : MapsTo f A' B') : AmbientSmooth A' B' f := by
  refine ⟨hm,fun x hx => ?_⟩
  obtain ⟨u,U,ho,hu,hd,he⟩ := hf.extendsAt x (ha hx)
  exact ⟨u,U,ho,hu,hd,he.mono (inter_subset_inter_left _ ha)⟩

theorem congr (hf : AmbientSmooth A B f) {f' : E → F} (he : EqOn f f' A) :
    AmbientSmooth A B f' := by
  refine ⟨fun x hx => (he hx) ▸ hf.maps hx,fun x hx => ?_⟩
  obtain ⟨u,U,ho,hu,hd,he'⟩ := hf.extendsAt x hx
  exact ⟨u,U,ho,hu,hd,he'.trans (he.mono inter_subset_left)⟩

theorem affine (L : E ≃ᴬ[ℝ] F) : ContDiff ℝ ∞ L := by
  let T := L.toContinuousAffineMap
  have he : ⇑L = fun x => T.contLinear x + T 0 := by
    funext x
    simpa using! T.map_vadd 0 x
  rw [he]
  exact T.contLinear.contDiff.add contDiff_const

theorem change {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (hf : AmbientSmooth A B f)
    (L : E ≃ᴬ[ℝ] E') (M : F ≃ᴬ[ℝ] F') :
    AmbientSmooth (L '' A) (M '' B) (M ∘ f ∘ L.symm) := by
  have hl : AmbientSmooth (L '' A) A L.symm := of_contDiff (affine _) (by
    rintro _ ⟨x,hx,rfl⟩
    rwa [L.symm_apply_apply])
  exact (of_contDiff (affine M) (mapsTo_image _ _)).comp (hf.comp hl)

end AmbientSmooth

section Inclusion

variable {I J : Time.Domain}

theorem inclusion_chart (h : I.carrier ⊆ J.carrier) (A : Time.Chart I) (B : Time.Chart J) :
    let T := B.forward ∘ A.backward
    ContDiff ℝ ∞ T ∧ (∀ s : I, T (A.forward s.val) =
      B.forward (I.inclusion h s).val) ∧
      ∀ r : ℝ, deriv T r * A.timeTangent = B.timeTangent := by
  intro T
  refine ⟨B.forward_smooth.comp A.backward_smooth,fun s => ?_,fun r => ?_⟩
  · simp [T,Time.Interval.inclusion]
  · have hd : HasDerivAt T (B.timeTangent * A.timeTangent) r :=
      (B.forward_deriv _).comp r (A.backward_deriv _)
    rw [hd.deriv]
    cases A <;> simp [Time.Chart.timeTangent]

theorem restrict_strips {A A' : Set (ℝ × E)} {B B' : Set (ℝ × F)}
    {u : ℝ × E → ℝ × F} {v : ℝ × F → ℝ × E}
    (hu : AmbientSmooth A B u) (hv : AmbientSmooth B A v)
    (he : InvOn u v B A) (ha : A' ⊆ A) (hb : B' ⊆ B)
    (hm : MapsTo u A' B') (hn : MapsTo v B' A') :
    AmbientSmooth A' B' u ∧ AmbientSmooth B' A' v ∧ InvOn u v B' A' :=
  ⟨hu.restrict ha hb hm,hv.restrict hb ha hn,he.mono hb ha⟩

end Inclusion
end Curvature.Graph
