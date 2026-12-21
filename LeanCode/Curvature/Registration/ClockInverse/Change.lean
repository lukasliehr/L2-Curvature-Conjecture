import Curvature.Geometry.NormalProduct.ClockChart

/-!
# Changing the spatial part of a relative clock chart

A local diffeomorphism preserving the first coordinate also preserves
membership in the physical time interval. Thus its inverse on the
ambient open set restricts to the required side at either face.

See `st:fd034-2:clock-inverse`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.ClockChart

open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {J : Time.Domain} {t : M → ℝ} {p : M}

theorem change_space (c : ClockChart I J t p) (Z : M → X)
    (φ : OpenPartialHomeomorph Model Model) (hp : c.e p ∈ φ.source) (hW : φ.source ⊆ c.W)
    (hf : ContDiffOn ℝ ∞ φ φ.source) (hi : ContDiffOn ℝ ∞ φ.symm φ.target)
    (ht : ∀ y, (φ y).1 = y.1)
    (hz : ∀ q ∈ c.e.source, c.e q ∈ φ.source → (φ (c.e q)).2 = Z q) :
    ∃ d : ClockChart I J t p, ⇑d.e = fun q => (t q,Z q) := by
  let e := c.e.trans φ.toPartialEquiv
  let G := fun q => (t q,Z q)
  have he (q) (hq : q ∈ e.source) : e q = G q :=
    Prod.ext ((ht _).trans (c.time q hq.1)) (hz _ hq.1 hq.2)
  let d : PartialEquiv M Model :=
    { toFun := G
      invFun := e.symm
      source := e.source
      target := e.target
      map_source' := fun q hq => (he q hq) ▸ e.map_source hq
      map_target' := fun _ hy => e.map_target hy
      left_inv' := fun q hq => (congrArg e.symm (he q hq).symm).trans (e.left_inv hq)
      right_inv' := fun y hy => (he _ (e.map_target hy)).symm.trans (e.right_inv hy) }
  have ho : IsOpen e.source := c.continuous.isOpen_inter_preimage c.open_source φ.open_source
  have hc : ContinuousOn e e.source := hf.continuousOn.comp
    (c.continuous.mono inter_subset_left) inter_subset_right
  have hd : e.target = φ.target ∩ (J.carrier ×ˢ (univ : Set X)) := by
    ext y
    change y ∈ φ.target ∧ φ.symm y ∈ c.e.target ↔ _
    refine and_congr_right fun hy => ?_
    have ht' : (φ.symm y).1 = y.1 :=
      (ht _).symm.trans (congrArg Prod.fst (φ.right_inv hy))
    rw [c.target,mem_inter_iff,and_iff_right (hW (φ.map_target hy))]
    simp only [mem_prod,ht',mem_univ]
  refine ⟨⟨d,⟨c.mem,hp⟩,ho,hc.congr (fun q hq => (he q hq).symm),
    c.continuous_inv.comp (hi.continuousOn.mono inter_subset_left) inter_subset_right,
    φ.target,φ.open_target,hd,fun _ _ => rfl,?_,?_⟩,rfl⟩
  · intro q hq a ha
    obtain ⟨f,U,ho,hm,hs,hf'⟩ := c.forward _ hq.1 _ ha
    refine ⟨φ ∘ f,U ∩ f ⁻¹' φ.source,hs.continuousOn.isOpen_inter_preimage ho φ.open_source,
      ⟨hm,?_⟩,hf.comp (hs.mono inter_subset_left) inter_subset_right,fun z hz hU => ?_⟩
    · rw [mem_preimage,(hf' _ ha hm).2]
      exact hq.2
    · obtain ⟨h₁,h₂⟩ := hf' z hz hU.1
      have hw : z ∈ e.source := ⟨h₁,by change c.e z ∈ φ.source; rw [← h₂]; exact hU.2⟩
      exact ⟨hw,(congrArg φ h₂).trans (he z hw)⟩
  · intro q hq a ha
    obtain ⟨f,U,ho,hm,hs,hf'⟩ := c.inverse _ hq.1 _ ha
    have hq' : φ (c.e q) = d q := he q hq
    refine ⟨f ∘ φ.symm,φ.target ∩ φ.symm ⁻¹' U,
      hi.continuousOn.isOpen_inter_preimage φ.open_target ho,?_,
      hs.comp (hi.mono inter_subset_left) inter_subset_right,fun y hy hU => ?_⟩
    · rw [← hq',mem_inter_iff,mem_preimage,φ.left_inv (show c.e q ∈ φ.source from hq.2)]
      exact ⟨φ.map_source hq.2,hm⟩
    · exact hf' (φ.symm y) hy.2 hU.2

def relative (c : ClockChart I J t p) (hv : ∀ q, t q ∈ J.carrier) :
    OpenPartialHomeomorph M (J × X) where
  toFun q := (⟨t q,hv q⟩,(c.e q).2)
  invFun y := c.e.symm (y.1.val,y.2)
  source := c.e.source
  target := (fun z : J × X => (z.1.val,z.2)) ⁻¹' c.W
  map_source' q hq := by
    change (t q,(c.e q).2) ∈ c.W
    rw [← c.time q hq,Prod.mk.eta]
    exact c.mem_W hq
  map_target' y hy := c.e.map_target (by rw [c.target]; exact ⟨hy,y.1.property,trivial⟩)
  left_inv' q hq := by
    change c.e.symm (t q,(c.e q).2) = _
    rw [← c.time q hq,Prod.mk.eta,c.e.left_inv hq]
  right_inv' y hy := by
    have hm : (y.1.val,y.2) ∈ c.e.target := by rw [c.target]; exact ⟨hy,y.1.property,trivial⟩
    exact Prod.ext (Subtype.ext (c.inverse_time hm)) (congrArg (fun z : Model => z.2) (c.e.right_inv hm))
  open_source := c.open_source
  open_target := c.isOpen.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  continuousOn_toFun := by
    have ht : ContinuousOn t c.e.source := c.continuous.fst.congr fun q hq => (c.time q hq).symm
    have hh : ContinuousOn (fun q => (⟨t q,hv q⟩ : J)) c.e.source :=
      Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr ht
    exact hh.prodMk c.continuous.snd
  continuousOn_invFun := c.continuous_inv.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z hz => by rw [c.target]; exact ⟨hz,z.1.property,trivial⟩)

end Curvature.Temporal.ClockChart
