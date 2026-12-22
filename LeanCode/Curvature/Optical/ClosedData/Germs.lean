import Curvature.Optical.ClosedData.Basic
import Curvature.Optical.Slab.Basic

/-!
# Calculus of open representatives of cap data

Keep open extensions through products, composition, inversion and
differentiation on a set of unique differentiability. In particular
the entire within derivative agrees with the ambient derivative on
the given side, not just its tangential components.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Coarea.ExtendsAt

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {x : E} {f : E → F} {g : E → G}

theorem regular (h : ExtendsAt ∞ S x f) (hx : x ∈ S) : ContDiffWithinAt ℝ ∞ f S x := by
  obtain ⟨k,U,ho,hm,hk,he⟩ := h
  have H := (hk.contDiffAt (ho.mem_nhds hm)).contDiffWithinAt (s := S)
  apply H.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)]
    with y hy hy' using (he ⟨hy,hy'⟩).symm

theorem derivative (h : ExtendsAt ∞ S x f) (hu : UniqueDiffOn ℝ S) :
    ExtendsAt ∞ S x (fderivWithin ℝ f S) := by
  obtain ⟨k,U,ho,hm,hk,he⟩ := h
  refine ⟨fderiv ℝ k,U,ho,hm,hk.fderiv_of_isOpen ho (by simp),?_⟩
  intro y hy
  have he' : k =ᶠ[𝓝[S] y] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy.2)]
      with z hz hz' using he ⟨hz,hz'⟩
  exact (fderivWithin_eq_fderiv (hu y hy.1)
    ((hk.contDiffAt (ho.mem_nhds hy.2)).differentiableAt (by simp))).symm.trans
      (he'.fderivWithin_eq (he hy))

theorem pair (h : ExtendsAt ∞ S x f) (h' : ExtendsAt ∞ S x g) :
    ExtendsAt ∞ S x (fun y => (f y,g y)) := by
  obtain ⟨k,U,ho,hm,hk,he⟩ := h
  obtain ⟨l,V,hv,hn,hl,hh⟩ := h'
  refine ⟨_,U ∩ V,ho.inter hv,⟨hm,hn⟩,
    (hk.mono inter_subset_left).prodMk (hl.mono inter_subset_right),?_⟩
  exact fun _ hy => Prod.ext (he ⟨hy.1,hy.2.1⟩) (hh ⟨hy.1,hy.2.2⟩)

theorem comp {T : Set F} {u : F → G} (h : ExtendsAt ∞ T (f x) u)
    (hf : ExtendsAt ∞ S x f) (hx : x ∈ S) (hm : MapsTo f S T) :
    ExtendsAt ∞ S x (u ∘ f) := by
  obtain ⟨k,U,ho,hu,hk,he⟩ := hf
  obtain ⟨l,V,hv,hn,hl,hh⟩ := h
  refine ⟨l ∘ k,U ∩ k ⁻¹' V,hk.continuousOn.isOpen_inter_preimage ho hv,
    ⟨hu,show k x ∈ V by rwa [he ⟨hx,hu⟩]⟩,
    hl.comp (hk.mono inter_subset_left) (fun _ hy => hy.2),?_⟩
  intro y hy
  have hky : k y ∈ V := hy.2.2
  rw [Function.comp_apply,Function.comp_apply,he ⟨hy.1,hy.2.1⟩]
  exact hh ⟨hm hy.1,by rwa [← he ⟨hy.1,hy.2.1⟩]⟩

theorem postcomp {D : Set F} {u : F → G} (hf : ExtendsAt ∞ S x f) (hx : x ∈ S)
    (ho : IsOpen D) (hp : f x ∈ D) (hu : ContDiffOn ℝ ∞ u D) :
    ExtendsAt ∞ S x (u ∘ f) :=
  comp (T := univ) ⟨u,D,ho,hp,hu,fun _ _ => rfl⟩ hf hx (mapsTo_univ _ _)

theorem smooth_comp {u : F → G} (hf : ExtendsAt ∞ S x f) (hx : x ∈ S)
    (hu : ContDiff ℝ ∞ u) : ExtendsAt ∞ S x (u ∘ f) :=
  hf.postcomp hx isOpen_univ (mem_univ _) hu.contDiffOn

theorem inv {u : E → ℝ} (h : ExtendsAt ∞ S x u) (hx : x ∈ S) (hu : u x ≠ 0) :
    ExtendsAt ∞ S x (fun y => (u y)⁻¹) :=
  h.postcomp hx (isOpen_ne_fun continuous_id continuous_const) (show u x ∈ {r : ℝ | r ≠ 0} from hu)
    (contDiffOn_id.inv fun _ hr => hr)

theorem inverse [CompleteSpace F] {L : E → F →L[ℝ] G} (h : ExtendsAt ∞ S x L)
    (hx : x ∈ S) (hi : (L x).IsInvertible) :
    ExtendsAt ∞ S x (fun y => (L y).inverse) := by
  refine h.postcomp (u := ContinuousLinearMap.inverse) hx (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := F) (F := G)) hi ?_
  rintro _ ⟨A,rfl⟩
  exact (contDiffAt_map_inverse A).contDiffWithinAt

theorem germ_iff {a c : ℝ} {w : ℝ × E} {u : ℝ × E → F} :
    ExtendsAt ∞ (Optical.ClosedData.cylinder a c E) w u ↔ Optical.Slab.Germ (Icc a c) u w := by
  rw [Optical.Slab.germ_iff]
  exact exists_comm

end Curvature.Coarea.ExtendsAt
