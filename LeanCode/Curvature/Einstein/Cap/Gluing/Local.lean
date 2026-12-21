import Curvature.Einstein.Cap.Gluing.Restrict
import Curvature.Registration.CompactInverse

/-!
# Locality of matching on the source and the target

For `st:einstein-b:cap-matching:same-side`, a glued map that agrees
locally with a matching isometry also has the same local inverse on
the target. This retains the extension condition on the inverse.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

variable {E F H K M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace P] [ChartedSpace H M] [ChartedSpace K P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J P} {A : Set M} {f : M → P}

theorem IsometryOn.of_local (ho : IsOpen A)
    (hl : ∀ p ∈ A, ∃ (B : Set M) (u : M → P), p ∈ B ∧ IsometryOn I J g h B u ∧ f =ᶠ[𝓝 p] u) :
    IsometryOn I J g h A f := by
  have hh (p) (hp : p ∈ A) : ∃ W, p ∈ W ∧ IsometryOn I J g h W f := by
    obtain ⟨B,u,hp',hu,he⟩ := hl p hp
    obtain ⟨V,hv,hvo,hm⟩ := mem_nhds_iff.mp he
    exact ⟨B ∩ V,⟨hp',hm⟩,(hu.restrict (hu.openSet.inter hvo) inter_subset_left).congr
      (fun _ hx => (hv hx.2).symm)⟩
  refine ⟨ho,?_,?_,?_⟩
  · intro p hp
    obtain ⟨W,hw,hf⟩ := hh p hp
    exact (hf.smooth.contMDiffAt (hf.openSet.mem_nhds hw)).contMDiffWithinAt
  · intro p hp
    obtain ⟨W,hw,hf⟩ := hh p hp
    exact hf.extensions p hw
  · intro p hp
    obtain ⟨W,hw,hf⟩ := hh p hp
    exact hf.metric p hw

end Curvature.Registration

namespace Curvature.Einstein.Cap.LocalMatch

local notation "R" => (𝓡∂ 4)

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {e e' : OpenPartialHomeomorph M P}

theorem local_diffeomorph (h : LocalMatch A B e) {f : M → P} {p : M}
    (hp : p ∈ e.source) (he : f =ᶠ[𝓝 p] e) : IsLocalDiffeomorphAt R R ∞ f p := by
  obtain ⟨V,hv,hvo,hm⟩ := mem_nhds_iff.mp he
  let r := e.restrOpen V hvo
  have hr := h.restrOpen V hvo
  exact ⟨{__ := r,contMDiffOn_toFun := hr.isometry.smooth,contMDiffOn_invFun := hr.inverse.smooth},
    ⟨hp,hm⟩,fun _ hx => hv hx.2⟩

omit [IsManifold R ∞ M] [IsManifold R ∞ P] [ChartedSpace Half M] [ChartedSpace Half P] in
private theorem inverse_germ {q : P} (hq : q ∈ e.target)
    (hp' : e.symm q ∈ e'.source) (he : ⇑e =ᶠ[𝓝 (e.symm q)] e') :
    q ∈ e'.target ∧ ⇑e.symm =ᶠ[𝓝 q] e'.symm := by
  have h : e' (e.symm q) = q := he.eq_of_nhds.symm.trans (e.right_inv hq)
  refine ⟨h ▸ e'.map_source hp',?_⟩
  have hc := e.continuousAt_symm hq
  filter_upwards [e.open_target.mem_nhds hq,hc.eventually he,
    hc.preimage_mem_nhds (e'.open_source.mem_nhds hp')] with y hy hey hsy
  exact (e'.left_inv hsy).symm.trans (congrArg e'.symm (hey.symm.trans (e.right_inv hy)))

theorem of_local (h : ∀ p ∈ e.source, ∃ f : OpenPartialHomeomorph M P,
    p ∈ f.source ∧ LocalMatch A B f ∧ ⇑e =ᶠ[𝓝 p] f) : LocalMatch A B e := by
  constructor
  · apply Registration.IsometryOn.of_local e.open_source
    intro p hp
    obtain ⟨f,hp',hf,he⟩ := h p hp
    exact ⟨_,_,hp',hf.isometry,he⟩
  · apply Registration.IsometryOn.of_local e.open_target
    intro q hq
    obtain ⟨f,hp',hf,he⟩ := h _ (e.map_target hq)
    obtain ⟨hq',he'⟩ := inverse_germ hq hp' he
    exact ⟨_,_,hq',hf.inverse,he'⟩
  · intro p hp v
    obtain ⟨f,hp',hf,he⟩ := h p hp
    rw [he.mfderiv_eq (I := R) (I' := R),he.eq_of_nhds]
    exact hf.future p hp' v
  · intro p hp
    obtain ⟨f,hp',hf,_⟩ := h p hp.1
    exact hf.source ⟨hp',hp.2⟩
  · intro p hp
    obtain ⟨f,hp',hf,he⟩ := h p hp
    rw [he.eq_of_nhds]
    exact hf.boundary p hp'
  · intro x hx
    obtain ⟨f,hp',hf,he⟩ := h _ hx
    exact he.eq_of_nhds.trans (hf.labels x hp')
  · intro x hx
    obtain ⟨f,hp',hf,he⟩ := h _ hx
    rw [he.mfderiv_eq (I := R) (I' := R)]
    exact hf.normal x hp'

end Curvature.Einstein.Cap.LocalMatch
