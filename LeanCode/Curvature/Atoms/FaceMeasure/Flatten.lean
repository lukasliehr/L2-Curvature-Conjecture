import Curvature.Atoms.FaceMeasure.Leaf

/-!
# Flattening an immersed surface inside a leaf

For Lemma 105.1 (`st:fb156-1:face-measure`), adjoin a transverse
coordinate to the two immersion parameters and invert locally. The
subspace topology excludes any other sheet in the final leaf chart.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Bel.Boundary
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold 𝓘(ℝ,Plane) ∞ B]

local notation "D" => 𝓘(ℝ,V)

private theorem straighten (hdim : finrank ℝ V = 3) {f : Plane → V}
    {O : Set Plane} (ho : IsOpen O) {z : Plane} (hz : z ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hi : Function.Injective (fderiv ℝ f z)) :
    ∃ (e : OpenPartialHomeomorph Box V) (_ : Box ≃L[ℝ] V),
      (0, z) ∈ e.source ∧ e.source ⊆ Prod.snd ⁻¹' O ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y, e (0,y) = f y := by
  let d := fderiv ℝ f z
  have hn : LinearMap.range d.toLinearMap ≠ ⊤ := by
    intro he
    have H := LinearMap.finrank_range_of_inj (f := d.toLinearMap) hi
    rw [he, finrank_top, hdim] at H
    norm_num [Plane, Sobolev.Domain] at H
  obtain ⟨v,hv⟩ := SetLike.exists_not_mem_of_ne_top _ hn rfl
  let L : Box →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight v +
    d.comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  have hl : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨r,y⟩ he
    change r • v + d y = 0 at he
    have hr : r = 0 := by
      by_contra h
      apply hv
      refine ⟨-r⁻¹ • y, ?_⟩
      change d (-r⁻¹ • y) = v
      rw [map_smul, eq_neg_of_add_eq_zero_right he, neg_smul, smul_neg, neg_neg,
        inv_smul_smul₀ h]
    rw [hr,zero_smul,zero_add] at he
    exact Prod.ext hr (hi (he.trans (map_zero d).symm))
  have hdim' : finrank ℝ Box = finrank ℝ V := by norm_num [Box, Plane, Sobolev.Domain, hdim, finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hdim').mp hl
  let l := (LinearEquiv.ofBijective L.toLinearMap ⟨hl,hs⟩).toContinuousLinearEquiv
  let G := fun u : Box => u.1 • v + f u.2
  have hG : ContDiffOn ℝ ∞ G (Prod.snd ⁻¹' O) :=
    (contDiffOn_fst.smul contDiffOn_const).add (hf.comp contDiffOn_snd (mapsTo_preimage _ _))
  have hd : HasFDerivAt G L (0,z) :=
    ((ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.smul_const v).add
      (((hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp (0,z)
        (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt)
  obtain ⟨e,he,hz',hU,he₁,he₂⟩ := smoothLocalInverse (L := l)
    (ho.preimage continuous_snd) (show ((0 : ℝ),z) ∈ Prod.snd ⁻¹' O from hz) hG (by simp) hd.fderiv
  exact ⟨e,l,hz',hU,he₁,he₂,fun y => by simp [he,G]⟩

theorem embedded_range (hdim : finrank ℝ V = 3) {k : B → Y}
    (hk : ContMDiff S D ∞ k) (hinj : ∀ p, Function.Injective (mfderiv S D k p))
    (hemb : Topology.IsEmbedding k) : IsEmbeddedSlice (V := V) ℝ Plane (range k) := by
  refine ⟨by norm_num [Plane,Sobolev.Domain],?_⟩
  rintro _ ⟨p,rfl⟩
  let c := chartAt Plane p
  let d := chartAt V (k p)
  have hp : p ∈ c.source := mem_chart_source _ _
  have hq : k p ∈ d.source := mem_chart_source _ _
  have hc : p ∈ (extChartAt S p).source := mem_extChartAt_source _
  have hd : k p ∈ (extChartAt D (k p)).source := mem_extChartAt_source _
  obtain ⟨f,U,H⟩ := chartExtensions_of_smooth hk _ _ _ hc hd
  have hf : Function.Injective (fderiv ℝ f (c p)) := by
    intro u v
    obtain ⟨u,rfl⟩ := (chartD_invertible S hc).surjective u
    obtain ⟨v,rfl⟩ := (chartD_invertible S hc).surjective v
    intro he
    change fderiv ℝ f (extChartAt S p p) _ = fderiv ℝ f (extChartAt S p p) _ at he
    rw [H.deriv hc H.mem (hk.mdifferentiable (by simp) p),
      H.deriv hc H.mem (hk.mdifferentiable (by simp) p)] at he
    exact congrArg _ (hinj p ((chartD_invertible D hd).injective he))
  have hfc (q : B) (hq : q ∈ c.source) (hU : c q ∈ U) :
      k q ∈ d.source ∧ f (c q) = d (k q) := by
    have hq' : q ∈ (extChartAt S p).source := (extChartAt_source (I := S) p).ge hq
    exact ⟨(extChartAt_source (I := D) (k p)).le (H.mapsTo _ hq' hU), H.agrees _ hq' hU⟩
  obtain ⟨e,l,he,hsub,he₁,he₂,hf'⟩ := straighten hdim (H.isOpen.inter c.open_target)
    (show c p ∈ U ∩ c.target from ⟨H.mem,c.map_source hp⟩) (H.smooth.mono inter_subset_left) hf
  let insert := fun y : Plane => ((0 : ℝ), y)
  have hi : Continuous insert := continuous_const.prodMk continuous_id
  obtain ⟨W,ho,hW⟩ := hemb.isInducing.isOpen_iff.mp
    (c.isOpen_inter_preimage (e.open_source.preimage hi))
  let Z := (d.trans e.symm).trans l.toHomeomorph.toOpenPartialHomeomorph
  let X := Z.restrOpen W ho
  have hm : X ∈ maximalAtlas D ∞ Y := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    have h₁ : ContMDiffOn D D ∞ d d.source := contMDiffOn_chart
    have h₂ : ContMDiffOn D D ∞ d.symm d.target := contMDiffOn_chart_symm
    refine ⟨l.contDiff.contMDiff.comp_contMDiffOn
      (he₂.contMDiffOn.comp (h₁.mono (fun _ hx => hx.1.1.1)) (fun _ hx => hx.1.1.2)),
      h₂.comp (he₁.contMDiffOn.comp l.symm.contDiff.contMDiff.contMDiffOn
        (fun _ hx => hx.1.2.1)) (fun _ hx => hx.1.2.2)⟩
  have hbase : k p ∈ X.source := by
    have hp' : p ∈ k ⁻¹' W := hW.ge ⟨hp,he⟩
    refine ⟨⟨⟨hq, ?_⟩, trivial⟩, hp'⟩
    have hh := e.map_source he
    rw [hf', (hfc p hp H.mem).2] at hh
    exact hh
  refine ⟨⟨X, hm, l.symm, 0, ?_⟩, hbase⟩
  intro q hq'
  have hq : q ∈ d.source := hq'.1.1.1
  have hdq : d q ∈ e.target := hq'.1.1.2
  change q ∈ range k ↔ (l.symm (l (e.symm (d q)))).1 = 0
  rw [ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨r,rfl⟩
    have hr : r ∈ c.source ∧ ((0 : ℝ), c r) ∈ e.source := hW.le hq'.2
    have heq : e (0,c r) = d (k r) := (hf' _).trans (hfc _ hr.1 (hsub hr.2).1).2
    rw [← heq,e.left_inv hr.2]
  · intro h0
    let y := (e.symm (d q)).2
    have hy : e.symm (d q) = (0,y) := Prod.ext h0 rfl
    have hY : y ∈ U ∩ c.target := hsub (e.map_target hdq)
    have hU : c (c.symm y) ∈ U := by rw [c.right_inv hY.2]; exact hY.1
    obtain ⟨hv,he'⟩ := hfc _ (c.map_target hY.2) hU
    refine ⟨c.symm y,d.injOn hv hq ?_⟩
    rw [← he', c.right_inv hY.2, ← hf', ← hy, e.right_inv hdq]

end Curvature.Atoms
