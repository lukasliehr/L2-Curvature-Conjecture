import Curvature.Bel.LevelCoordinate
import Curvature.ProductSlab.Regions.Data
import Curvature.ProductSlab.Regions.LevelArea

/-!
# Local coordinates adapted to an optical function

For the coordinate formula of `st:fm158-1:region-data`. Local coordinates `(t,z,y)` of the slab with
`z = w` keep the time, so they are a family of charts of Σ whose inverse is smooth jointly with the
time up to the caps. They exist near every point. Extend w across the cap in a chart of Σ and
replace a spatial coordinate with nonzero partial of w by w.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.NormalProduct

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Slab (SmoothParam Germ side coord)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Slices

variable {E : Type*} [NormedAddCommGroup E]

/-- The restriction to the time t of a local homeomorphism which preserves the time. -/
def timeSlice (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (h : ∀ z ∈ Θ.source, (Θ z).1 = z.1) (t : ℝ) : OpenPartialHomeomorph E E where
  toFun y := (Θ (t,y)).2
  invFun y := (Θ.symm (t,y)).2
  source := {y | (t,y) ∈ Θ.source}
  target := {y | (t,y) ∈ Θ.target}
  map_source' y hy := by
    have he : (t,(Θ (t,y)).2) = Θ (t,y) := Prod.ext (h _ hy).symm rfl
    exact he ▸ Θ.map_source hy
  map_target' y hy := by
    have h₁ := h _ (Θ.map_target hy)
    rw [Θ.right_inv hy] at h₁
    have he : (t,(Θ.symm (t,y)).2) = Θ.symm (t,y) := Prod.ext h₁ rfl
    exact he ▸ Θ.map_target hy
  left_inv' y hy := by
    have he : (t,(Θ (t,y)).2) = Θ (t,y) := Prod.ext (h _ hy).symm rfl
    change (Θ.symm (t,(Θ (t,y)).2)).2 = y
    rw [he,Θ.left_inv hy]
  right_inv' y hy := by
    have h₁ := h _ (Θ.map_target hy)
    rw [Θ.right_inv hy] at h₁
    have he : (t,(Θ.symm (t,y)).2) = Θ.symm (t,y) := Prod.ext h₁ rfl
    change (Θ (t,(Θ.symm (t,y)).2)).2 = y
    rw [he,Θ.right_inv hy]
  open_source := Θ.open_source.preimage (Continuous.prodMk_right t)
  open_target := Θ.open_target.preimage (Continuous.prodMk_right t)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (Θ.continuousOn.comp (Continuous.prodMk_right t).continuousOn fun _ hy => hy)
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (Θ.continuousOn_symm.comp (Continuous.prodMk_right t).continuousOn fun _ hy => hy)

end Slices

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M}

namespace OpticalFunction

/-- Local coordinates `(t,z,y) ∈ [0,S] × ℝ × ℝ²` on the product with `z = w`. For every time they
form a smooth chart of Σ, whose model space is split by a linear isomorphism. The domain and the
range are relatively open in the slab, and the coordinates and their inverse are smooth up to the
caps. -/
structure LevelChart (Q : P.OpticalFunction) where
  split : E ≃L[ℝ] ℝ × R₂
  chart : ℝ → OpenPartialHomeomorph M E
  atlas : ∀ t ∈ Icc 0 P.S, chart t ∈ maximalAtlas 𝓘(ℝ,E) ∞ M
  level : ∀ t ∈ Icc 0 P.S, ∀ x ∈ (chart t).source, (split (chart t x)).1 = Q.w (t,x)
  source : Set (ℝ × M)
  source_open : IsOpen source
  mem_source : ∀ t ∈ Icc 0 P.S, ∀ x, (t,x) ∈ source ↔ x ∈ (chart t).source
  target : Set (ℝ × ℝ × R₂)
  target_open : IsOpen target
  mem_target : ∀ t ∈ Icc 0 P.S, ∀ q, (t,q) ∈ target ↔ split.symm q ∈ (chart t).target
  smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun p : ℝ × M => chart p.1 p.2)
    (P.carrier ∩ source)
  inverse : ContMDiffOn 𝓘(ℝ,ℝ × ℝ × R₂) 𝓘(ℝ,E) ∞
    (fun q : ℝ × ℝ × R₂ => (chart q.1).symm (split.symm q.2)) (Icc 0 P.S ×ˢ univ ∩ target)

variable (Q : P.OpticalFunction)

/-- Near any point of the product, the caps included, there are local coordinates with `z = w`. -/
theorem exists_levelChart {p : ℝ × M} (hp : p ∈ P.carrier) :
    ∃ X : Q.LevelChart, p ∈ X.source := by
  obtain ⟨t₀,x₀⟩ := p
  have ht₀ : t₀ ∈ Icc 0 P.S := hp.1
  let χ := chartAt E x₀
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ χ.source := mem_chart_source E x₀
  let A : E ≃L[ℝ] ℝ × R₂ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin,P.slab.dimension])
  let B : (ℝ × E) ≃L[ℝ] (ℝ × ℝ) × R₂ := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ R₂).symm
  obtain ⟨U,g,hU,hz,hg,he⟩ := (Q.smooth χ hχ t₀ ht₀ x₀ hx₀).open_extension
  let V : Set (ℝ × E) := U ∩ univ ×ˢ χ.target
  have hV : IsOpen V := hU.inter (isOpen_univ.prod χ.open_target)
  have hzV : (t₀,χ x₀) ∈ V := ⟨hz,mem_univ _,χ.map_source hx₀⟩
  have hgV : ContDiffOn ℝ ∞ g V := hg.mono inter_subset_left
  have hu {z : ℝ × E} (hz : z ∈ V) (ht : z.1 ∈ Icc 0 P.S) : g z = Q.w (z.1,χ.symm z.2) :=
    he ⟨⟨ht,mem_univ _⟩,hz.1⟩
  let D : ℝ × E →L[ℝ] ℝ := fderiv ℝ g (t₀,χ x₀)
  have hD : HasFDerivAt g D (t₀,χ x₀) :=
    ((hgV.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨v,hv⟩ : ∃ v, D (0,v) ≠ 0 := by
    by_contra! h0
    refine (Q.regular.level ht₀).regular x₀ (mem_univ _) ?_
    have h1 : HasFDerivAt (fun y : E => (t₀,y)) (ContinuousLinearMap.inr ℝ ℝ E) (χ x₀) :=
      (hasFDerivAt_const t₀ _).prodMk (hasFDerivAt_id _)
    have h2 := (hD.comp (χ x₀) h1).hasMFDerivAt.comp x₀
      ((contMDiffAt_of_mem_maximalAtlas hχ hx₀).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun x => Q.w (t₀,x)) (by
      have hc : ContinuousAt (fun x => (t₀,χ x)) x₀ :=
        continuousAt_const.prodMk (χ.continuousAt hx₀)
      filter_upwards [hc.preimage_mem_nhds (hV.mem_nhds hzV),χ.open_source.mem_nhds hx₀]
        with y hy hs
      refine Eq.trans ?_ (hu hy ht₀).symm
      exact congrArg (fun z => Q.w (t₀,z)) (χ.left_inv hs).symm)
    refine ContinuousLinearMap.ext fun w => ?_
    exact (DFunLike.congr_fun h3.mfderiv w).trans (h0 _)
  have hf : HasFDerivAt (fun z => (z.1,g z)) ((ContinuousLinearMap.fst ℝ ℝ E).prod D)
      (t₀,χ x₀) := hasFDerivAt_fst.prodMk hD
  have hs : Function.Surjective (fderiv ℝ (fun z => (z.1,g z)) (t₀,χ x₀)) := fun a => by
    rw [hf.fderiv]
    refine ⟨(a.1,((a.2 - D (a.1,0))/D (0,v)) • v),Prod.ext rfl ?_⟩
    have h1 : ((a.1,((a.2 - D (a.1,0))/D (0,v)) • v) : ℝ × E) =
        (a.1,0) + ((a.2 - D (a.1,0))/D (0,v)) • (0,v) := by simp
    change D _ = a.2
    rw [h1,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
    ring
  obtain ⟨Θ,h1,h2,h3,h4,h5⟩ := Coarea.local_coordinates B hV hzV
    (contDiff_fst.contDiffOn.prodMk hgV) hs
  have h₁ (z : ℝ × E) : (Θ z).1 = z.1 := congrArg (Prod.fst : ℝ × ℝ → ℝ) (h5 z)
  have h₂ (z : ℝ × E) : (A (Θ z).2).1 = g z := congrArg (Prod.snd : ℝ × ℝ → ℝ) (h5 z)
  let σ (t : ℝ) : OpenPartialHomeomorph E E := timeSlice Θ (fun z _ => h₁ z) t
  let O : Set (ℝ × M) := univ ×ˢ χ.source ∩ (fun p => (p.1,χ p.2)) ⁻¹' Θ.source
  let W : Set (ℝ × ℝ × R₂) := (fun q => (q.1,A.symm q.2)) ⁻¹' Θ.target
  have hc : ContinuousOn (fun p : ℝ × M => (p.1,χ p.2)) (univ ×ˢ χ.source) :=
    continuous_fst.continuousOn.prodMk (χ.continuousOn.comp continuous_snd.continuousOn
      fun p hp => hp.2)
  have hA : ContDiff ℝ ∞ (fun q : ℝ × ℝ × R₂ => (q.1,A.symm q.2)) :=
    contDiff_fst.prodMk (A.symm.contDiff.comp contDiff_snd)
  have hσ (t : ℝ) {v : E} (hv : v ∈ (σ t).target) : (σ t).symm v ∈ χ.target :=
    (h2 ((σ t).map_target hv)).2.2
  refine ⟨{
    split := A
    chart := fun t => χ.trans (σ t)
    atlas := fun t ht => ?_
    level := fun t ht x hx => ?_
    source := O
    source_open := hc.isOpen_inter_preimage (isOpen_univ.prod χ.open_source) Θ.open_source
    mem_source := fun t ht x => ?_
    target := W
    target_open := Θ.open_target.preimage hA.continuous
    mem_target := fun t ht q => ?_
    smooth := ?_
    inverse := ?_ },⟨⟨mem_univ _,hx₀⟩,h1⟩⟩
  · have h₃ := (mem_maximalAtlas_iff_contMDiffOn χ).mp hχ
    refine (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_,?_⟩
    · have h₄ : ContDiffOn ℝ ∞ (fun y => (Θ (t,y)).2) (σ t).source :=
        contDiff_snd.comp_contDiffOn (h3.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun y hy => hy)
      exact h₄.contMDiffOn.comp (h₃.1.mono fun x hx => hx.1) fun x hx => hx.2
    · have h₄ : ContDiffOn ℝ ∞ (fun y => (Θ.symm (t,y)).2) (σ t).target :=
        contDiff_snd.comp_contDiffOn (h4.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun y hy => hy)
      exact h₃.2.comp (h₄.contMDiffOn.mono fun y hy => hy.1) fun y hy => hy.2
  · have h₃ : (t,χ x) ∈ Θ.source := hx.2
    exact (h₂ (t,χ x)).trans ((hu (h2 h₃) ht).trans
      (congrArg (fun x => Q.w (t,x)) (χ.left_inv hx.1)))
  · exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨mem_univ _,h.1⟩,h.2⟩⟩
  · exact ⟨fun h => ⟨h,hσ t h⟩,fun h => h.1⟩
  · have h₃ : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ × E) ∞ (fun p : ℝ × M => (p.1,χ p.2))
        (univ ×ˢ χ.source) :=
      contMDiffOn_fst.prodMk_space ((contMDiffOn_of_mem_maximalAtlas hχ).comp contMDiffOn_snd
        fun p hp => hp.2)
    exact (contDiff_snd.comp_contDiffOn h3).contMDiffOn.comp
      (h₃.mono fun p hp => hp.2.1) fun p hp => hp.2.2
  · have h₃ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × R₂ => (Θ.symm (q.1,A.symm q.2)).2) W :=
      contDiff_snd.comp_contDiffOn (h4.comp hA.contDiffOn fun q hq => hq)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
      (h₃.contMDiffOn.mono inter_subset_right) fun q hq => hσ q.1 hq.2

end OpticalFunction

end Curvature.ProductSlab.NormalProduct
