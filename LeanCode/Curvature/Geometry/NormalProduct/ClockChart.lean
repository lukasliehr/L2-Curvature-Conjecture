import Curvature.Geometry.NormalProduct.ClockChart.Construction

/-!
# Smooth spatial velocity on an open clock chart

In `st:main:normal-product` the real clock derivative of the normal
velocity is one. The spatial components extend to an open Euclidean
set, so their flow can be taken before restricting to the allowed times.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {J : Time.Domain}
    {p : M} {g : BilinearField I M} [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- Divide the smooth unit normal by its positive clock derivative. -/
theorem SmoothMetric.smooth_normalVelocity (hg : SmoothMetric I g)
    (ht : SmoothScalar I t) (hT : ∀ p, clockSquare I g t p < 0) :
    SmoothField I (normalVelocity I g t) := by
  intro p a ha
  obtain ⟨N,U,A⟩ := hg.smooth_normal ht hT p a ha
  obtain ⟨τ,V,B⟩ := ht p a ha
  let L := U ∩ V
  let d (x : E) := fderiv ℝ τ x (N x)
  have ho : IsOpen L := A.isOpen.inter B.isOpen
  have hd : ContDiffOn ℝ ∞ d L :=
    ((B.smooth.fderiv_of_isOpen B.isOpen (by simp)).mono inter_subset_right).clm_apply
      (A.smooth.mono inter_subset_left)
  have he (q : M) (hq : q ∈ (extChartAt I a).source) (hy : extChartAt I a q ∈ L) :
      (d (extChartAt I a q))⁻¹ = lapse I g t q := by
    have H := hg.normalVelocity_clock (hT q)
    rw [normalVelocity,map_smul,smul_eq_mul,B.deriv hq hy.2,ContinuousLinearMap.comp_apply,
      ← A.eval hq hy.1] at H
    exact (inv_eq_of_mul_eq_one_left H)
  let W := L ∩ d ⁻¹' ({0} : Set ℝ)ᶜ
  have hw : IsOpen W := hd.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  have hm : extChartAt I a p ∈ L := ⟨A.mem,B.mem⟩
  have hn : d (extChartAt I a p) ≠ 0 := by
    intro hz
    have H := he p ha hm
    rw [hz,inv_zero] at H
    exact (lapse_pos (hT p)).ne H
  refine ⟨fun y => (d y)⁻¹ • N y,W,hw,⟨hm,hn⟩,?_,?_⟩
  · apply hw.contDiffOn_iff.mpr
    intro y hy
    exact ((hd.contDiffAt (ho.mem_nhds hy.1)).inv hy.2).smul
      (A.smooth.contDiffAt (A.isOpen.mem_nhds hy.1.1))
  · intro y hy
    obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hy.1
    dsimp only
    rw [vectorEntry_apply hq,normalVelocity,map_smul,he _ hq hy.2.1,A.eval hq hy.2.1.1]

namespace Temporal.ClockChart
open Harmonic (X)

local notation "A" => 𝓘(ℝ,Model)

theorem velocity_extension (c : ClockChart I J t p)
    (hg : SmoothMetric I g) (ht : SmoothScalar I t) (hT : ∀ q, clockSquare I g t q < 0) :
    ∃ (U : Set Model) (V : Model → X), IsOpen U ∧ c.e p ∈ U ∧ U ⊆ c.W ∧
      ContDiffOn ℝ ∞ V U ∧ ∀ q ∈ c.e.source, c.e q ∈ U →
        (mfderiv I A c.e q (normalVelocity I g t q) : Model) = (1,V (c.e q)) := by
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨N,D,N'⟩ := hg.smooth_normalVelocity ht hT p p hp
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.forward p c.mem p hp
  obtain ⟨ψ,V,ho',hm',hψ,hψ'⟩ := c.inverse p c.mem p hp
  let W := (V ∩ ψ ⁻¹' (U ∩ D)) ∩ c.W
  have hw : IsOpen W := (hψ.continuousOn.isOpen_inter_preimage ho'
    (ho.inter N'.isOpen)).inter c.isOpen
  have hv : c.e p ∈ W := by
    refine ⟨⟨hm',?_⟩,c.mem_W c.mem⟩
    rw [mem_preimage,(hψ' _ (c.e.map_source c.mem) hm').2,c.e.left_inv c.mem]
    exact ⟨hm,N'.mem⟩
  have hs : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (N x)) (U ∩ D) :=
    ((hf.fderiv_of_isOpen ho (by simp)).mono inter_subset_left).clm_apply
      (N'.smooth.mono inter_subset_right)
  refine ⟨W,fun y => (fderiv ℝ f (ψ y) (N (ψ y))).2,hw,hv,inter_subset_right,
    (hs.comp (hψ.mono (fun _ h => h.1.1)) (fun _ h => h.1.2)).snd,?_⟩
  intro q hq hW
  obtain ⟨ha,hx⟩ := hψ' _ (c.e.map_source hq) hW.1.1
  rw [c.e.left_inv hq] at ha hx
  have hD : extChartAt I p q ∈ U ∩ D := by rw [← hx]; exact hW.1.2
  apply Prod.ext (c.time_velocity hq hg (hT q))
  dsimp only
  rw [hx,N'.eval ha hD.2,c.derivative ha ho hD.1 hf he]
  rfl

end Temporal.ClockChart
end Curvature
