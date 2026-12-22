import Curvature.Optical.CutAmbient.Box
import Curvature.Optical.ClosedData.Interior

/-!
# Smooth ambient boxes through either cap

Closed-data construction for `st:ff098-1:ambient`. Symmetrize the
spatial extension and use local congruence of nondegenerate symmetric
forms to keep it positive. The lapse, phase and spatial form are then
restricted to one common product neighbourhood.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Chart CutAmbient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M)
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M} {z : ℝ × E}

local notation "S" => 𝓘(ℝ,E)

private theorem spatial_extension (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) :
    ∃ (h : ℝ × E → Form E) (V : Set (ℝ × E)), IsOpen V ∧ coords χ p ∈ V ∧
      ContDiffOn ℝ ∞ h V ∧ EqOn h (d.ambient.spatialIn χ) (cylinder a c E ∩ V) ∧
      (∀ z u v, h z u v = h z v u) ∧ ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < h z u u := by
  obtain ⟨k,U,ho,hm,hk,he⟩ := d.spatial_ext χ hχ p hp hx
  let h (z : ℝ × E) := (1/2 : ℝ) • (k z + (k z).flip)
  have hh : ContDiffOn ℝ ∞ h U :=
    (hk.add ((flipOp (E := E) (F := ℝ)).contDiff.comp_contDiffOn hk)).const_smul (1/2 : ℝ)
  have ha (z u v) : h z u v = 1/2 * (k z u v + k z v u) := rfl
  have hs (z u v) : h z u v = h z v u := by rw [ha,ha,add_comm]
  have he' (z : ℝ × E) (hz : z ∈ cylinder a c E ∩ U) (hy : z.2 ∈ χ.target) :
      h z = d.ambient.spatialIn χ z := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have hsymm := ((d.riemannian z.1 hz.1.1).toSmoothMetric.chart_metric hχ).symm _ hy u v
    rw [ha,he hz,Data.spatialIn,hsymm]
    ring
  let x := coords χ p
  have hpos (v : E) (hv : v ≠ 0) : 0 < h x v v := by
    rw [he' _ ⟨mem hp.1,hm⟩ (χ.map_source hx)]
    exact d.spatialIn_positive hχ hp hx v hv
  have hi : (h x).IsInvertible := by
    apply Form.invertible_of_injective
    intro u v huv
    by_contra hne
    have H := hpos _ (sub_ne_zero.mpr hne)
    rw [map_sub (h x),huv,sub_self,zero_apply] at H
    exact lt_irrefl _ H
  have hv := (hh.continuousOn.continuousAt (ho.mem_nhds hm)).tendsto.eventually
    (Form.eventually_congruent hi (hs x))
  obtain ⟨V,hV,hvo,hxv⟩ := mem_nhds_iff.mp hv
  refine ⟨h,(U ∩ Prod.snd ⁻¹' χ.target) ∩ V,
    (ho.inter (χ.open_target.preimage continuous_snd)).inter hvo,
    ⟨⟨hm,χ.map_source hx⟩,hxv⟩,hh.mono (fun _ hz => hz.1.1),
    fun z hz => he' _ ⟨hz.1,hz.2.1.1⟩ hz.2.1.2,hs,?_⟩
  intro z hz u hu
  obtain ⟨L,hL⟩ := (hV hz.2).2 (hs z)
  rw [hL]
  exact hpos _ ((map_ne_zero_iff L L.injective).mpr hu)

theorem phase_fderiv_eq {Q : Set (ℝ × E)} {F : ℝ × E → ℝ}
    (ho : IsOpen Q) (hz : z ∈ cylinder a c E ∩ Q) (hf : ContDiffOn ℝ ∞ F Q)
    (he : EqOn F (scalar χ d.U) (cylinder a c E ∩ Q)) :
    fderiv ℝ F z = d.dUIn χ z := by
  have H : F =ᶠ[𝓝[cylinder a c E] z] scalar χ d.U := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz.2)]
      with y h₁ h₂ using he ⟨h₁,h₂⟩
  exact (fderivWithin_eq_fderiv (unique d.lt _ hz.1)
    ((hf.contDiffAt (ho.mem_nhds hz.2)).differentiableAt (by simp))).symm.trans
      (H.fderivWithin_eq (he hz))

/-- The box is contained in the spatial chart and, on the given side,
the three fields are represented simultaneously. -/
structure InBox (d : ClosedData a c E M) (χ : OpenPartialHomeomorph M E)
    (D : Box E) : Prop where
  chart : χ ∈ maximalAtlas S ∞ M
  target : ∀ z ∈ D.W, z.2 ∈ χ.target ∧ (z.1,χ.symm z.2) ∈ d.Ω
  lapse : EqOn D.n (d.ambient.lapseIn χ) (cylinder a c E ∩ D.W)
  spatial : EqOn D.h (d.ambient.spatialIn χ) (cylinder a c E ∩ D.W)
  phase : EqOn D.U (scalar χ d.U) (cylinder a c E ∩ D.W)

/-- The closed-data case of `st:ff098-1:ambient`. -/
theorem ambient_box (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ∃ D : Box E, coords χ p ∈ D.W ∧ d.InBox χ D := by
  let x := coords χ p
  let φ := (OpenPartialHomeomorph.refl ℝ).prod χ
  have hm : p ∈ φ.source := ⟨mem_univ _,hx⟩
  have hφ := (φ.isOpen_inter_preimage_symm d.isOpen).mem_nhds (x := x)
    ⟨φ.map_source hm,show φ.symm (φ p) ∈ d.Ω by rw [φ.left_inv hm]; exact hp.2⟩
  obtain ⟨n,U,ho,hu,hn,en⟩ := d.lapse_ext χ hχ p hp.1 hx
  obtain ⟨h,V,hv,hw,hh,eh,hs,hpos⟩ := d.spatial_extension hχ hp.1 hx
  obtain ⟨F,Q,hq,hl,hf,ef⟩ := d.phase_ext χ hχ p hp hx
  have hc : x ∈ cylinder a c E := mem hp.1.1
  have hnx : 0 < n x := by
    rw [en ⟨hc,hu⟩,d.lapseIn_eq hx]
    exact d.positive _ hp.1.1 _
  have htu : (n x)⁻¹ * fderiv ℝ F x (time E) < 0 := by
    rw [en ⟨hc,hu⟩,d.phase_fderiv_eq hq ⟨hc,hl⟩ hf ef]
    exact d.TUIn_negative hχ hp hx
  have hn' := hn.continuousOn.continuousAt (ho.mem_nhds hu)
  have hf' : ContinuousAt (fun z => (n z)⁻¹ * fderiv ℝ F z (time E)) x :=
    (hn'.inv₀ hnx.ne').mul (((hf.fderiv_of_isOpen hq (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := time E))).continuousOn.continuousAt (hq.mem_nhds hl))
  have hloc : ∀ᶠ z in 𝓝 x, z ∈ φ.target ∩ φ.symm ⁻¹' d.Ω ∧ z ∈ U ∧ z ∈ V ∧ z ∈ Q ∧
      0 < n z ∧ (n z)⁻¹ * fderiv ℝ F z (time E) < 0 := by
    filter_upwards [hφ,ho.mem_nhds hu,hv.mem_nhds hw,hq.mem_nhds hl,
      (continuousAt_const (y := 0)).eventually_lt hn' hnx,hf'.eventually_lt continuousAt_const htu]
      with z h₁ h₂ h₃ h₄ h₅ h₆ using ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨J,Y,hJ,hj,hY,hy,hsub⟩ := mem_nhds_prod_iff'.mp hloc
  let W := J ×ˢ Y
  have hU : W ⊆ U := fun _ hz => (hsub hz).2.1
  have hV : W ⊆ V := fun _ hz => (hsub hz).2.2.1
  have hQ : W ⊆ Q := fun _ hz => (hsub hz).2.2.2.1
  have hN (z) (hz : z ∈ W) : 0 < n z := (hsub hz).2.2.2.2.1
  let g (z) := productForm (n z) (h z)
  have hg : IsMetricOn g W := by
    refine ⟨hJ.prod hY,productForm_smooth (hn.mono hU) (hh.mono hV),?_,
      fun z hz => productForm_invertible (hN z hz) (hpos z (hV hz))⟩
    intro z _ u v
    unfold g
    rw [productForm_apply,productForm_apply,hs z u.2 v.2,mul_right_comm]
  have H : NormalFoliation.Block W n h g :=
    ⟨hg,hn.mono hU,hN,hh.mono hV,fun z hz => hpos z (hV hz),
      fun z _ => productForm_apply (n z) (h z)⟩
  let D : Box E := ⟨d.interior.dimension,J,Y,hJ,hY,n,h,g,F,H,hf.mono hQ,
    fun _ hz => (hsub hz).2.2.2.2.2⟩
  exact ⟨D,⟨hj,hy⟩,hχ,fun _ hz => ⟨(hsub hz).1.1.2,(hsub hz).1.2⟩,
    fun _ hz => en ⟨hz.1,hU hz.2⟩,fun _ hz => eh ⟨hz.1,hV hz.2⟩,
    fun _ hz => ef ⟨hz.1,hQ hz.2⟩⟩

end Curvature.Optical.ClosedData
