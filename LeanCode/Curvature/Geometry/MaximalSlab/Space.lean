import Curvature.Geometry.MaximalSlab.Flat

/-!
# The temporal spacetime underlying a maximal slab

The spatial projection of a flattening chart is a chart of the
*given* smooth embedded fibre. Its derivative is invertible because
the full chart and the tangent inclusion are injective, and the time
component vanishes identically.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X)
open Temporal (Leaf inclusion FlatChart Model)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Model)

private theorem inverse_smooth {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S ∞ N] (χ : OpenPartialHomeomorph N X)
    (hc : ContMDiffOn S S ∞ χ χ.source)
    (hi : ∀ q ∈ χ.source, Function.Injective (mfderiv S S χ q)) :
    ContMDiffOn S S ∞ χ.symm χ.target := by
  intro y hy
  let q := χ.symm y
  let e := chartAt X q
  let f := e.symm.trans χ
  have he : q ∈ e.source := mem_chart_source _ _
  have hx : q ∈ χ.source := χ.map_target hy
  have hf : y ∈ f.target := ⟨hy,he⟩
  have hd : ContDiffAt ℝ ∞ f (e q) := by
    have H : ContMDiffAt S S ∞ χ (e.symm (e q)) := by
      rw [e.left_inv he]
      exact hc.contMDiffAt (χ.open_source.mem_nhds hx)
    exact contMDiffAt_iff_contDiffAt.mp
      (H.comp _ (contMDiffOn_chart_symm.contMDiffAt
        (e.open_target.mem_nhds (e.map_source he))))
  have hinj : Function.Injective (fderiv ℝ f (e q)) := by
    have H := hi q hx
    rw [((hc.contMDiffAt (χ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)).mfderiv] at H
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at H
    exact H
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f (e q)).toLinearMap hinj).toContinuousLinearEquiv
  have hd' : HasFDerivAt f (L : X →L[ℝ] X) (f.symm y) :=
    (hd.differentiableAt (by simp)).hasFDerivAt
  have hψ := (f.contDiffAt_symm (f₀' := L) hf hd' hd).contMDiffAt
  have hχ : ContMDiffAt S S ∞ e.symm (f.symm y) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source he))
  apply ((hχ.comp y hψ).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [f.open_target.eventually_mem hf] with z hz
  exact (e.left_inv hz.2).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

include h

theorem flatten (s : J) (p : Leaf J t s) :
    ∃ (c : FlatChart A J t p.val) (χ : OpenPartialHomeomorph (Leaf J t s) X),
      χ ∈ maximalAtlas S ∞ (Leaf J t s) ∧ χ.source = (inclusion J t s) ⁻¹' c.e.source ∧
        ∀ q ∈ χ.source, c.e q.val = (0,χ q) := by
  classical
  obtain ⟨c⟩ := h.flat_chart p.val
  let j := inclusion J t s
  let U := j ⁻¹' c.e.source
  let V := (fun z : X => ((0:ℝ),z)) ⁻¹' c.e.target
  let f := fun q : Leaf J t s => (c.e q.val).2
  have hu : IsOpen U := c.open_source.preimage continuous_subtype_val
  have hv : IsOpen V := by
    have he : V = (fun z : X => ((0:ℝ),z)) ⁻¹' c.W := by
      ext z
      simp [V,c.target]
    rw [he]
    exact c.isOpen.preimage (continuous_const.prodMk continuous_id)
  have he (q : Leaf J t s) (hq : q ∈ U) : c.e q.val = (0,f q) :=
    Prod.ext ((c.level q.val hq).mp (q.property.trans p.property.symm)) rfl
  have hm (q : Leaf J t s) (hq : q ∈ U) : f q ∈ V := by
    change (0,f q) ∈ c.e.target
    rw [← he q hq]
    exact c.e.map_source hq
  have hj (y) (hy : y ∈ V) : t (c.e.symm (0,y)) = s.val := by
    refine Eq.trans ?_ p.property
    rw [c.level _ (c.e.map_target hy),c.e.right_inv
      (show (0,y) ∈ c.e.target from hy)]
  let d := fun y => if hy : y ∈ V then (⟨c.e.symm (0,y),hj y hy⟩ : Leaf J t s) else p
  have hd (y) (hy : y ∈ V) : (d y).val = c.e.symm (0,y) := by simp [d,hy]
  have hF (x : Leaf J t s) (hx : x ∈ U) : ContMDiffAt S B ∞ (c.e ∘ j) x :=
    (c.smooth hx).comp x ((h.level s).smooth x)
  have hf : ContMDiffOn S S ∞ f U :=
    fun x hx => (((show ContMDiff B S ∞ Prod.snd from contDiff_snd.contMDiff) _).comp x (hF x hx)).contMDiffWithinAt
  let χ : OpenPartialHomeomorph (Leaf J t s) X :=
    { toFun := f
      invFun := d
      source := U
      target := V
      map_source' := hm
      map_target' := fun y hy => by
        change (d y).val ∈ c.e.source
        rw [hd y hy]
        exact c.e.map_target hy
      left_inv' := fun q hq => by
        apply Subtype.ext
        rw [hd _ (hm q hq),← he q hq]
        exact c.e.left_inv hq
      right_inv' := fun y hy => by
        unfold f
        rw [hd y hy,c.e.right_inv (show (0,y) ∈ c.e.target from hy)]
      open_source := hu
      open_target := hv
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := by
        apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
        exact (c.continuous_inv.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hz => hz)).congr hd }
  refine ⟨c,χ,(mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨hf,inverse_smooth χ hf ?_⟩,rfl,he⟩
  intro q hq
  let L := ContinuousLinearMap.inr ℝ ℝ X
  have hL : MDifferentiableAt S B L (χ q) := L.differentiableAt.mdifferentiableAt
  have he' : c.e ∘ j =ᶠ[𝓝 q] L ∘ χ := (hu.eventually_mem hq).mono he
  have hh := he'.mfderiv_eq (I := S) (I' := B)
  rw [mfderiv_comp q ((c.smooth hq).mdifferentiableAt (by simp))
    ((h.level s).smooth.mdifferentiable (by simp) q),
    mfderiv_comp q hL ((hf.contMDiffAt (hu.mem_nhds hq)).mdifferentiableAt (by simp))] at hh
  intro v w hvw
  apply h.immersion s q
  apply (c.invertible h.slab.dimension hq).injective
  exact (DFunLike.congr_fun hh v).trans
    ((congrArg (mfderiv S B L (χ q)) hvw).trans (DFunLike.congr_fun hh w).symm)

theorem space : Temporal.Space A g J t := ⟨h.slab,h.onto,h.atlas,h.flatten⟩

end Curvature.MaximalSlab
