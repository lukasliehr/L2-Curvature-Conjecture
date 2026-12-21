import Curvature.Geometry.NormalProduct.ClockChart.Basic
import Curvature.Geometry.HalfSpaceInverse
import Curvature.Geometry.Time.Coordinate
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Transversality of the clock to the flattened level

For `st:main:normal-product`, represent the clock smoothly on the
full model around the chosen point. The differential is nonzero,
vanishes in the spatial directions, and has the prescribed one-sided
sign in the transverse direction at an attained end.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {J : Time.Domain}
    {p : M}

namespace FlatChart
variable (c : FlatChart I J t p)

/-- A single open extension in flattening coordinates. -/
theorem clock_extension (ht : SmoothScalar I t) :
    ∃ (F : Model → ℝ) (U : Set Model), IsOpen U ∧ c.e p ∈ U ∧ U ⊆ c.W ∧
      ContDiffOn ℝ ∞ F U ∧ ∀ y ∈ c.e.target, y ∈ U → F y = t (c.e.symm y) := by
  have ha := mem_extChartAt_source (I := I) p
  obtain ⟨f,V,ho,hm,hf,he⟩ := c.inverse p c.mem p ha
  obtain ⟨τ,D,B⟩ := ht p p ha
  have hw : IsOpen (V ∩ f ⁻¹' D) := hf.continuousOn.isOpen_inter_preimage ho B.isOpen
  have hp := c.e.map_source c.mem
  have hc : c.e p ∈ c.W := by rw [c.target] at hp; exact hp.1
  refine ⟨τ ∘ f,(V ∩ f ⁻¹' D) ∩ c.W,hw.inter c.isOpen,⟨⟨hm,?_⟩,hc⟩,inter_subset_right,
    (B.smooth.comp (hf.mono inter_subset_left) inter_subset_right).mono inter_subset_left,?_⟩
  · rw [mem_preimage,(he _ hp hm).2,c.e.left_inv c.mem]
    exact B.mem
  · intro y hy hu
    obtain ⟨hz,hz'⟩ := he y hy hu.1.1
    rw [Function.comp_apply,hz',B.agrees _ hz]
    rw [← hz']
    exact hu.1.2

variable {U : Set Model} {F : Model → ℝ} (ho : IsOpen U) (hm : c.e p ∈ U) (hw : U ⊆ c.W)
    (hf : ContDiffOn ℝ ∞ F U) (he : ∀ y ∈ c.e.target, y ∈ U → F y = t (c.e.symm y))

include hw he in
theorem clock_face (y : Model) (hy : y ∈ U) (h₀ : y.1 = 0) : F y = t p := by
  have hm : y ∈ c.e.target := by rw [c.target]; exact ⟨hw hy,fun _ => h₀.ge⟩
  rw [he y hm hy,c.level _ (c.e.map_target hm),c.e.right_inv hm]
  exact h₀

include ho hm hw hf he in
theorem spatial_zero (v : X) : fderiv ℝ F (c.e p) (0,v) = 0 := by
  let L := ContinuousLinearMap.inr ℝ ℝ X
  have hp : L (c.e p).2 = c.e p := Prod.ext c.center.symm rfl
  have hd := (hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have heq : F ∘ L =ᶠ[𝓝 (c.e p).2] fun _ => t p := by
    have hu : L (c.e p).2 ∈ U := hp ▸ hm
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hu)] with x hx
    exact c.clock_face hw he _ hx rfl
  have hd' : DifferentiableAt ℝ F (L (c.e p).2) := hp ▸ hd
  have h := heq.fderiv_eq (𝕜 := ℝ)
  rw [(hd'.hasFDerivAt.comp _ L.hasFDerivAt).fderiv,hp,fderiv_const_apply] at h
  exact DFunLike.congr_fun h v

include ho hm hw hf he in
theorem transverse {g : BilinearField I M} (h : clockSquare I g t p < 0) :
    fderiv ℝ F (c.e p) (1,0) ≠ 0 := by
  have hd := (hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have heq : t =ᶠ[𝓝 p] F ∘ c.e := by
    filter_upwards [c.open_source.mem_nhds c.mem,
      (c.smooth c.mem).continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with z hz hU
    rw [Function.comp_apply,he _ (c.e.map_source hz) hU,c.e.left_inv hz]
  intro hv
  have hn : fderiv ℝ F (c.e p) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have hew : w = w.1 • ((1,0) : Model) + (0,w.2) := by simp [Prod.smul_mk]
    rw [hew,map_add,map_smul,hv,c.spatial_zero ho hm hw hf he,smul_zero,zero_add,zero_apply]
  have hd' := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ hd.mdifferentiableAt ((c.smooth c.mem).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd'
  have hz : mvfderiv I t p = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [mvfderiv,hd']
    change fderiv ℝ F (c.e p) (mfderiv I 𝓘(ℝ,Model) c.e p v) = 0
    rw [hn,zero_apply]
  rw [clockSquare,gradient,hz,map_zero,map_zero] at h
  exact lt_irrefl _ h

include ho hm hw hf he in
theorem clock_sign (hτ : fderiv ℝ F (c.e p) (1,0) ≠ 0) {ε : ℝ} (hε : ε * ε = 1)
    (hb : ∀ r ∈ J.carrier, 0 ≤ ε * (r - t p)) (ht : ∀ q, t q ∈ J.carrier) :
    ∃ V : Set Model, IsOpen V ∧ c.e p ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, 0 ≤ ε * (F y - t p) ↔ 0 ≤ y.1 := by
  let G (y : Model) : Model := (ε * (F y - t p),y.2)
  let L := ContinuousLinearMap.fst ℝ ℝ X
  have hd := (hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have hG : ContDiffOn ℝ ∞ G U :=
    (contDiffOn_const.mul (hf.sub contDiffOn_const)).prodMk contDiff_snd.contDiffOn
  have hface (y) (hy : y ∈ U) (h₀ : L y = 0) : L (G y) = 0 := by
    change ε * (F y - t p) = 0
    rw [c.clock_face hw he _ hy h₀,sub_self,mul_zero]
  have hl : IsLocalMinOn (L ∘ G) {y : Model | 0 ≤ y.1} (c.e p) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with y hy hU
    have hT : y ∈ c.e.target := by rw [c.target]; exact ⟨hw hU,fun _ => hy⟩
    change L (G (c.e p)) ≤ ε * (F y - t p)
    rw [hface _ hm c.center,he _ hT hU]
    exact hb _ (ht _)
  have hv : ((1,0) : Model) ∈ posTangentConeAt {y : Model | 0 ≤ y.1} (c.e p) := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_halfSpace_ge (LinearMap.fst ℝ ℝ X).isLinear 0).segment_subset c.center.ge
      (show 0 ≤ (c.e p + ((1,0) : Model)).1 by simp [c.center])
  have hg := (hG.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have hle := hl.hasFDerivWithinAt_nonneg (L.hasFDerivAt.comp _ hg.hasFDerivAt).hasFDerivWithinAt hv
  change 0 ≤ L (fderiv ℝ G (c.e p) (1,0)) at hle
  have heq : L (fderiv ℝ G (c.e p) (1,0)) = ε * fderiv ℝ F (c.e p) (1,0) := by
    have h := (hd.hasFDerivAt.sub_const (t p)).const_mul ε
    exact DFunLike.congr_fun ((L.hasFDerivAt.comp _ hg.hasFDerivAt).unique h) (1,0)
  have hne : ε ≠ 0 := fun h => by rw [h,zero_mul] at hε; exact zero_ne_one hε
  have hp := lt_of_le_of_ne hle (Ne.symm (heq.trans_ne (mul_ne_zero hne hτ)))
  exact halfSpace_sign (τ := L) (n := (1,0)) rfl c.center ho hm hG hface hp

end FlatChart
end Curvature.Temporal
