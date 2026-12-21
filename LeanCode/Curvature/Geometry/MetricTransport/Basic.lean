import Curvature.Geometry.Current.Tangent
import Curvature.Geometry.RicciFrames
import Curvature.Geometry.Bianchi
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Local transport by a metric diffeomorphism

For `st:fd029-1:transport` it suffices to have a smooth metric pullback
on an open set of equal-dimensional manifolds. Nondegeneracy forces the
differential to be invertible. An interior point therefore has interior
image, including in the case of relative diffeomorphisms.
-/

open Filter Module Set Manifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]

structure MetricTransport (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (g : BilinearField I M) (h : BilinearField J N) (Φ : M → N) (U : Set M) : Prop where
  isOpen : IsOpen U
  smooth : ContMDiffOn I J ∞ Φ U
  dim : finrank ℝ E = finrank ℝ F
  metric : ∀ z ∈ U, ∀ u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v)

namespace MetricTransport

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N} {Φ : M → N} {U : Set M} {p : M}
    (P : MetricTransport I J g h Φ U)

include P in
theorem mdiff (hp : p ∈ U) : MDifferentiableAt I J Φ p :=
  (P.smooth.contMDiffAt (P.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (hg : SmoothMetric I g) (hh : SmoothMetric J h)

include P hg

theorem bijective (hp : p ∈ U) : Function.Bijective (mfderiv I J Φ p) := by
  letI := tangent_finite I p
  letI := tangent_finite J (Φ p)
  have hi : Function.Injective (mfderiv I J Φ p) := by
    intro u v huv
    apply hg.nondegenerate p
    ext w
    rw [P.metric _ hp,P.metric _ hp,huv]
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv I J Φ p).toLinearMap) ?_).mp hi⟩
  rw [tangent_finrank,tangent_finrank,P.dim]

theorem interior (hp : p ∈ U) (hi : I.IsInteriorPoint p) : J.IsInteriorPoint (Φ p) :=
  (P.mdiff hp).isInteriorPoint_of_surjective_mfderiv (P.bijective hg hp).2 hi

include hh

/-- An open coordinate domain on which both metric representatives and
the local map give the original geometric pullback. -/
theorem chart (hp : p ∈ U) (hi : I.IsInteriorPoint p) :
    let f := writtenInExtChartAt I J p Φ
    ∃ (W : Set E) (V : Set F), ChartRepresentative I J Φ p (Φ p) p f W ∧
      W ⊆ (extChartAt I p).target ∧ MapsTo (extChartAt I p).symm W U ∧
      MetricPullbackOn f (hg.representative p) (hh.representative (Φ p)) W W V := by
  intro f
  obtain ⟨A,hA⟩ := hg.representative_spec p
  obtain ⟨B,hB⟩ := hh.representative_spec (Φ p)
  let α := extChartAt I p
  let β := extChartAt J (Φ p)
  let D := U ∩ Φ ⁻¹' β.source
  let C := _root_.interior α.target ∩ α.symm ⁻¹' D
  have hc : ContMDiffOn 𝓘(ℝ,E) I ∞ α.symm α.target := contMDiffOn_extChartAt_symm _
  have hb : ContMDiffOn J 𝓘(ℝ,F) ∞ β β.source := by
    unfold β
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have ho : IsOpen C := (hc.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior (P.smooth.continuousOn.isOpen_inter_preimage P.isOpen
      (isOpen_extChartAt_source _))
  have hs : ContDiffOn ℝ ∞ f C := contMDiffOn_iff_contDiffOn.mp
    (hb.comp (P.smooth.comp (hc.mono (fun _ hz => interior_subset hz.1))
      (fun _ hz => hz.2.1)) (fun _ hz => hz.2.2))
  let W := (C ∩ f ⁻¹' B) ∩ A
  have hw : IsOpen W := (hs.continuousOn.isOpen_inter_preimage ho
    hB.metric.isOpen).inter hA.metric.isOpen
  have he (z) (hz : z ∈ α.source) : f (α z) = β (Φ z) := by
    change β (Φ (α.symm (α z))) = _
    rw [α.left_inv hz]
  have hm : α p ∈ W := by
    refine ⟨⟨⟨I.isInteriorPoint_iff.mp hi,?_⟩,?_⟩,hA.mem⟩
    · rw [mem_preimage,α.left_inv hA.source]
      exact ⟨hp,hB.source⟩
    · rw [mem_preimage,he _ hA.source]
      exact hB.mem
  have hf : ContDiffOn ℝ ∞ f W := hs.mono (fun _ hz => hz.1.1)
  have hD (z) (hz : z ∈ α.source) (hwz : α z ∈ W) : z ∈ D := by
    have hu : α.symm (α z) ∈ D := hwz.1.1.2
    rwa [α.left_inv hz] at hu
  have R : ChartRepresentative I J Φ p (Φ p) p f W :=
    ⟨hw,hm,hf,fun z hz hwz => (hD z hz hwz).2,fun z hz _ => he z hz⟩
  have hsub : W ⊆ α.target := fun _ hz => interior_subset hz.1.1.1
  refine ⟨W,B,R,hsub,fun _ hz => hz.1.1.2.1,hA.metric.mono hw inter_subset_right,
    hB.metric,hf,hw.uniqueDiffOn,Subset.rfl,fun _ hz => hz.1.2,P.dim,?_⟩
  intro y hy u v
  obtain ⟨z,hz,rfl⟩ := α.surjOn (hsub hy)
  obtain ⟨u,rfl⟩ := (chartD_invertible I hz).surjective u
  obtain ⟨v,rfl⟩ := (chartD_invertible I hz).surjective v
  have hU := (hD z hz hy).1
  have hV : β (Φ z) ∈ B := (he z hz) ▸ (show f (α z) ∈ B from hy.1.2)
  rw [hA.eval hz hy.2,R.deriv hz hy (P.mdiff hU),R.deriv hz hy (P.mdiff hU),
    he z hz,hB.eval (hD z hz hy).2 hV,P.metric z hU]

theorem mixed (hp : p ∈ U) (hi : I.IsInteriorPoint p) (u v w : TangentSpace I p) :
    mfderiv I J Φ p (hg.mixed p u v w) =
      hh.mixed (Φ p) (mfderiv I J Φ p u) (mfderiv I J Φ p v) (mfderiv I J Φ p w) := by
  obtain ⟨W,V,R,_,_,Q⟩ := P.chart hg hh hp hi
  have ha := mem_extChartAt_source (I := I) p
  have hb := mem_extChartAt_source (I := J) (Φ p)
  apply (chartD_invertible J hb).injective
  rw [← R.deriv ha R.mem (P.mdiff hp),SmoothMetric.mixed,SmoothMetric.mixed,
    (chartD_invertible I ha).self_apply_inverse,(chartD_invertible J hb).self_apply_inverse,
    Q.curvatureOp_map R.mem,R.deriv ha R.mem (P.mdiff hp),R.deriv ha R.mem (P.mdiff hp),
    R.deriv ha R.mem (P.mdiff hp),R.agrees _ ha R.mem]

theorem four (hp : p ∈ U) (hi : I.IsInteriorPoint p) (u v w z : TangentSpace I p) :
    hg.four p u v w z = hh.four (Φ p) (mfderiv I J Φ p u) (mfderiv I J Φ p v)
      (mfderiv I J Φ p w) (mfderiv I J Φ p z) := by
  rw [hg.lower_mixed,hh.lower_mixed,P.metric p hp,P.mixed hg hh hp hi]

theorem ricci (hp : p ∈ U) (hi : I.IsInteriorPoint p) (u v : TangentSpace I p) :
    hg.ricciValue p u v = hh.ricciValue (Φ p) (mfderiv I J Φ p u) (mfderiv I J Φ p v) := by
  obtain ⟨W,V,R,_,_,Q⟩ := P.chart hg hh hp hi
  have ha := mem_extChartAt_source (I := I) p
  rw [hg.ricciValue_eq,hh.ricciValue_eq,Q.ricci_map R.mem,
    R.deriv ha R.mem (P.mdiff hp),R.deriv ha R.mem (P.mdiff hp),R.agrees _ ha R.mem]

theorem jet (hp : p ∈ U) (hi : I.IsInteriorPoint p) (k : ℕ)
    (v : Fin (4+k) → TangentSpace I p) :
    hg.jet k p v = hh.jet k (Φ p) (fun i => mfderiv I J Φ p (v i)) := by
  obtain ⟨W,V,R,_,_,Q⟩ := P.chart hg hh hp hi
  have ha := mem_extChartAt_source (I := I) p
  have H := Q.curvatureJet_map k R.mem (fun i => chartD I p p (v i))
  simp_rw [R.deriv ha R.mem (P.mdiff hp),R.agrees _ ha R.mem] at H
  exact H

theorem ricciJet (hp : p ∈ U) (hi : I.IsInteriorPoint p) (k : ℕ)
    (v : Fin (2+k) → TangentSpace I p) :
    hg.ricciJet k p v = hh.ricciJet k (Φ p) (fun i => mfderiv I J Φ p (v i)) := by
  obtain ⟨W,V,R,_,_,Q⟩ := P.chart hg hh hp hi
  have ha := mem_extChartAt_source (I := I) p
  have H := Q.covJet_map
    ((covTwo (E := E)).contDiff.comp_contDiffOn Q.source.smooth_ricci)
    ((covTwo (E := F)).contDiff.comp_contDiffOn Q.target.smooth_ricci)
    (fun _ hy v => Q.ricci_map hy (v 0) (v 1)) k _ R.mem (fun i => chartD I p p (v i))
  simp_rw [R.deriv ha R.mem (P.mdiff hp),R.agrees _ ha R.mem] at H
  exact H

theorem vacuum (hp : p ∈ U) (hi : I.IsInteriorPoint p) (hv : hh.ricciJet 0 (Φ p) = 0) :
    hg.ricciJet 0 p = 0 := by
  ext v
  rw [P.ricciJet hg hh hp hi,hv]
  rfl

end MetricTransport
end Curvature
