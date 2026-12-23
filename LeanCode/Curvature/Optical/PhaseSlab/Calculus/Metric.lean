import Curvature.Geometry.Observer
import Curvature.Geometry.OrientedVolume.Basis
import Curvature.Optical.PhaseSlab.Calculus.Regular
import Curvature.Optical.PhaseSlab.Calculus.Trace

/-!
# Lorentzian metrics on a closed slab

The metrics of `st:fm064-1:slab-calculus`. At every point of `J × Σ`, also at the caps, the metric
is a form of signature `(-,+,+,+)` on `V_p = ℝ × T_pΣ`. In a product chart its components are smooth
within `K = J × O`. The transition between two product charts carries one expression of the metric
to the other, which gives the transformation law of the Christoffel coefficients within the slab.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SlabCalculus

open AngularGeometry AngularGeometry.NormalSlab Atlas
open Chart (Form Lin gram gram_apply)
open ClosedData (coords)
open Slab (side coord change)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

local notation "𝓢" => 𝓘(ℝ,E)

section Frame

variable {χ ξ : OpenPartialHomeomorph M E} {p : ℝ × M}

/-- The coordinates `C_χ(s,Y) = (s,dχ_p Y)` on `V_p = ℝ × T_pΣ`. -/
def chartFrame (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) :
    (ℝ × TangentSpace 𝓢 p.2) ≃L[ℝ] ℝ × E :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (differential hχ hx)

/-- The basis `C_χ⁻¹e_a` consists of the time vector and the spatial coordinate vectors. -/
theorem chartFrame_basis (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) (u : E) :
    (chartFrame hχ hx).symm (1,0) = (1,0) ∧
      (chartFrame hχ hx).symm (0,u) = (0,(differential hχ hx).symm u) :=
  ⟨Prod.ext rfl (map_zero (differential hχ hx).symm),rfl⟩

/-- The differential of a spatial transition is `dχ_p (dη_p)⁻¹`. -/
theorem spatial_transition (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source) (u : E) :
    fderiv ℝ (χ ∘ ξ.symm) (ξ p.2) u = differential hχ hx ((differential hξ hy).symm u) :=
  Atlas.transition_apply hξ hy hχ hx u

/-- The transition from the coordinates y of `ξ` to the coordinates x of `χ` has the differential
`A = C_χ C_ξ⁻¹`, also at the caps. -/
theorem transition_deriv (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source) (u : ℝ × E) :
    fderivWithin ℝ (change ξ χ) (side J.carrier E) (coords ξ p) u =
      chartFrame hχ hx ((chartFrame hξ hy).symm u) := by
  have h := transition_frame hξ hχ hp hy hx ((chartFrame hξ hy).symm u)
  have he : frame ξ p ((chartFrame hξ hy).symm u) = u := (chartFrame hξ hy).apply_symm_apply u
  rw [he] at h
  exact h

/-- The coefficients `W^k_{ab} = ∂_a A^k_b` of a transition are symmetric, also at the caps. -/
theorem transition_symm (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source) (a b : ℝ × E) :
    fderivWithin ℝ (fderivWithin ℝ (change ξ χ) (side J.carrier E)) (side J.carrier E)
        (coords ξ p) a b =
      fderivWithin ℝ (fderivWithin ℝ (change ξ χ) (side J.carrier E)) (side J.carrier E)
        (coords ξ p) b a := by
  have hU := (isOpen_univ (X := ℝ)).prod (ξ.isOpen_inter_preimage_symm χ.open_source)
  have hz : coords ξ p ∈ univ ×ˢ (ξ.target ∩ ξ.symm ⁻¹' χ.source) :=
    ⟨mem_univ _,Slab.overlap hy hx⟩
  have hs : coords ξ p ∈ side J.carrier E := ⟨hp,mem_univ _⟩
  have hc := Slab.change_smooth hξ hχ
  have hu := side_unique J E
  have he : fderivWithin ℝ (change ξ χ) (side J.carrier E) =ᶠ[𝓝[side J.carrier E] coords ξ p]
      fderiv ℝ (change ξ χ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw hw'
    exact ((hc.contDiffAt (hU.mem_nhds hw')).differentiableAt (by simp)).fderivWithin (hu w hw)
  have hd := ((hc.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)
  rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hs),hd.fderivWithin (hu _ hs)]
  exact ((hc.contDiffAt (hU.mem_nhds hz)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (n := 2) (by rw [minSmoothness_of_isRCLikeNormedField]) a b

end Frame

/-- The components of a field of forms on the spaces `V_p` in the bases `C_χ⁻¹e_a`. -/
def formIn (g : ℝ × M → Form (ℝ × E)) (χ : OpenPartialHomeomorph M E) (z : ℝ × E) :
    Form (ℝ × E) :=
  let C : ℝ × E →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv 𝓢 𝓢 χ.symm z.2 : E →L[ℝ] E)
  (g (z.1,χ.symm z.2)).bilinearComp C C

variable (J E M) in
/-- A smooth Lorentzian metric on the slab `J × Σ`, a form of signature `(-,+,+,+)` on each space
`V_p = ℝ × T_pΣ`. Values at times outside J have no significance. -/
structure SlabMetric where
  form : ℝ × M → Form (ℝ × E)
  symm : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ X Y, form p X Y = form p Y X
  lorentz : ∀ p : ℝ × M, p.1 ∈ J.carrier →
    ∃ b : Basis (Fin 4) ℝ (ℝ × E), Observer.LorentzFrame (form p).toBilinForm b 0
  smooth : ∀ χ ∈ maximalAtlas 𝓢 ∞ M, ∀ m : ℕ, ContDiffOn ℝ m (formIn form χ) (region J χ)

namespace SlabMetric

variable (g : SlabMetric J E M) {χ ξ : OpenPartialHomeomorph M E} {p : ℝ × M} {z : ℝ × E}

/-- The metric in a product chart. -/
abbrev inChart (χ : OpenPartialHomeomorph M E) : ℝ × E → Form (ℝ × E) := formIn g.form χ

theorem inChart_frame (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) (X Y : ℝ × E) :
    g.inChart χ (coords χ p) (chartFrame hχ hx X) (chartFrame hχ hx Y) = g.form p X Y := by
  change g.form (p.1,χ.symm (χ p.2)) ((chartFrame hχ hx).symm (chartFrame hχ hx X))
    ((chartFrame hχ hx).symm (chartFrame hχ hx Y)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    χ.left_inv hx]

theorem inChart_apply (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ) (X Y : ℝ × E) :
    g.inChart χ z X Y = g.form (z.1,χ.symm z.2)
      ((chartFrame (p := (z.1,χ.symm z.2)) hχ (χ.map_target hz.2)).symm X)
      ((chartFrame (p := (z.1,χ.symm z.2)) hχ (χ.map_target hz.2)).symm Y) := by
  have h := g.inChart_frame (p := (z.1,χ.symm z.2)) hχ (χ.map_target hz.2)
    ((chartFrame (p := (z.1,χ.symm z.2)) hχ (χ.map_target hz.2)).symm X)
    ((chartFrame (p := (z.1,χ.symm z.2)) hχ (χ.map_target hz.2)).symm Y)
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← h]
  exact congrArg (fun y => g.inChart χ (z.1,y) X Y) (χ.right_inv hz.2).symm

theorem nondegenerate (hp : p.1 ∈ J.carrier) : Function.Injective (g.form p) := by
  obtain ⟨b,hb⟩ := g.lorentz p hp
  refine (injective_iff_map_eq_zero _).mpr fun X h => b.ext_elem fun j => ?_
  have hj : g.form p X (b j) = b.repr X j * if j = 0 then -1 else 1 := by
    conv_lhs => rw [← b.sum_repr X]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · exact congrArg (b.repr X j * ·) ((hb j j).trans (if_pos rfl))
    · intro i _ hi
      rw [show g.form p (b i) (b j) = 0 from (hb i j).trans (if_neg hi),mul_zero]
    · simp
  rw [h,zero_apply] at hj
  rw [map_zero]
  have hs : (if j = 0 then (-1:ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  exact (mul_eq_zero.mp hj.symm).resolve_right hs

theorem inChart_symm (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ) (X Y : ℝ × E) :
    g.inChart χ z X Y = g.inChart χ z Y X := by
  rw [g.inChart_apply hχ hz,g.inChart_apply hχ hz]
  exact g.symm (z.1,χ.symm z.2) hz.1 _ _

theorem inChart_smooth (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) :
    ContDiffOn ℝ ∞ (g.inChart χ) (region J χ) := contDiffOn_infty.mpr (g.smooth χ hχ)

variable [FiniteDimensional ℝ E]

/-- The metric matrix is invertible in every chart. -/
theorem inChart_invertible (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ) :
    (g.inChart χ z).IsInvertible := by
  refine Chart.Form.invertible_of_injective ((injective_iff_map_eq_zero _).mpr fun X hX => ?_)
  let C := chartFrame (p := (z.1,χ.symm z.2)) hχ (χ.map_target hz.2)
  have h : g.form (z.1,χ.symm z.2) (C.symm X) = 0 := ContinuousLinearMap.ext fun Y => by
    have hY := g.inChart_apply hχ hz X (C Y)
    rw [hX,zero_apply,C.symm_apply_apply] at hY
    exact hY.symm
  have h0 := (injective_iff_map_eq_zero _).mp (g.nondegenerate (p := (z.1,χ.symm z.2)) hz.1) _ h
  exact (map_eq_zero_iff _ C.symm.injective).mp h0

/-- The metric in a chart as a local metric on `K = J × O`. -/
def chart (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) : LocalMetric (ℝ × E) ℝ where
  toPatch := patch J χ isOpen_univ
  g := g.inChart χ
  smooth_g := (g.inChart_smooth hχ).mono fun _ h => mem_patchK.mp h
  symm := fun _ h => g.inChart_symm hχ (mem_patchK.mp h)
  invertible := fun _ h => g.inChart_invertible hχ (mem_patchK.mp h)

/-- The transition of two product charts carries the two expressions of the metric to each other. -/
theorem transition (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M) :
    Change (g.chart hξ) (g.chart hχ) (change ξ χ) (univ ×ˢ (ξ.target ∩ ξ.symm ⁻¹' χ.source)) where
  isOpen := isOpen_univ.prod (ξ.isOpen_inter_preimage_symm χ.open_source)
  sub := prod_mono Subset.rfl inter_subset_left
  smooth := (Slab.change_smooth hξ hχ).mono inter_subset_right
  slab := Slab.change_maps J.carrier ξ χ
  maps := fun z hz => ⟨⟨hz.1.1,mem_univ _⟩,mem_univ _,χ.map_source hz.2.2.2⟩
  angles := rfl
  invertible := by
    intro z hz
    let p : ℝ × M := (z.1,ξ.symm z.2)
    have hc : coords ξ p = z := Prod.ext rfl (ξ.right_inv hz.2.2.1)
    refine ⟨(chartFrame (p := p) hξ (ξ.map_target hz.2.2.1)).symm.trans
      (chartFrame (p := p) hχ hz.2.2.2),ContinuousLinearMap.ext fun X => ?_⟩
    have h := transition_deriv (p := p) hχ hξ hz.1.1 hz.2.2.2 (ξ.map_target hz.2.2.1) X
    rw [hc] at h
    exact h.symm
  metric := by
    intro z hz X Y
    let p : ℝ × M := (z.1,ξ.symm z.2)
    have hc : coords ξ p = z := Prod.ext rfl (ξ.right_inv hz.2.2.1)
    have h (X : ℝ × E) := transition_deriv (p := p) hχ hξ hz.1.1 hz.2.2.2 (ξ.map_target hz.2.2.1) X
    rw [hc] at h
    have hm := g.inChart_frame (p := p) hχ hz.2.2.2
      ((chartFrame (p := p) hξ (ξ.map_target hz.2.2.1)).symm X)
      ((chartFrame (p := p) hξ (ξ.map_target hz.2.2.1)).symm Y)
    change g.inChart ξ z X Y = g.inChart χ (change ξ χ z)
      (fderivWithin ℝ (change ξ χ) (side J.carrier E) z X)
      (fderivWithin ℝ (change ξ χ) (side J.carrier E) z Y)
    rw [h,h,g.inChart_apply hξ ⟨hz.1.1,hz.2.2.1⟩]
    exact hm.symm

end SlabMetric

end Curvature.Optical.SlabCalculus
