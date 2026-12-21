import Curvature.Introduction.Propagation.Observer
import Curvature.Introduction.Propagation.Graph.Coordinates

/-!
# Pulling ambient jets through a local immersion up to a time face

For `st:fe001-1:graph-observer`, use the isometry calculation on the
interior of the source chart. On the chart target the full differential
is the within derivative, continuous up to each included time face.
This argument needs only relative smoothness of the map.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X)
open Registration.Scalar (Target)
open Sobolev (axis)
open Einstein (point)


open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Propagation
open Chart

private theorem jet_on_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → Chart.Form E} {G : Target → Chart.Form Target}
    {f : E → Target} {U D : Set E} {V : Set Target} {x : E}
    (hH : IsMetricOn H U) (hG : IsMetricOn G V) (hd : UniqueDiffOn ℝ D)
    (hu : D ⊆ U) (hf : ContDiffOn ℝ ∞ f D) (hm : MapsTo f D V)
    (hdim : finrank ℝ E = finrank ℝ Target)
    (hi : ∀ z ∈ D, ∀ u v, H z u v =
      G (f z) (fderivWithin ℝ f D z u) (fderivWithin ℝ f D z v))
    (hx : x ∈ D) (hc : x ∈ closure (interior D))
    (j : ℕ) (v : Fin (4+j) → E) :
    curvatureJet H j x v =
      curvatureJet G j (f x) (fun i => fderivWithin ℝ f D x (v i)) := by
  letI := FiniteDimensional.complete ℝ E
  have P : MetricPullbackOn f H G (interior D) (interior D) V := by
    refine ⟨hH.mono isOpen_interior (interior_subset.trans hu),hG,hf.mono interior_subset,
      isOpen_interior.uniqueDiffOn,Subset.rfl,hm.mono_left interior_subset,hdim,?_⟩
    intro z hz u w
    rw [hi z (interior_subset hz),fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]
  have ha : ContinuousOn (fun z => curvatureJet H j z v) D :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (4+j) => E) ℝ v).continuous
      |>.comp_continuousOn ((hH.smooth_curvatureJet j).continuousOn.mono hu)
  have hb : ContinuousOn (fun z => curvatureJet G j (f z)
      (fun i => fderivWithin ℝ f D z (v i))) D := by
    let L := ContinuousLinearMap.id ℝ (Target [×4+j]→L[ℝ] ℝ)
    apply L.continuous_uncurry_of_multilinear.comp_continuousOn
      (f := fun z => (curvatureJet G j (f z), fun i => fderivWithin ℝ f D z (v i)))
    exact ((hG.smooth_curvatureJet j).continuousOn.comp hf.continuousOn hm).prodMk
      (continuousOn_pi.mpr fun _ => (hf.continuousOn_fderivWithin hd
        (by simp)).clm_apply continuousOn_const)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hc
  refine tendsto_nhds_unique_of_eventuallyEq ((ha x hx).mono interior_subset)
    ((hb x hx).mono interior_subset) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [P.curvatureJet_map j hz,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]

end Propagation

namespace Temporal.Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

variable {Y : M → Target} {U : Set M} {G : Target → Chart.Form Target} {V : Set Target}

omit [FiniteDimensional ℝ E] in
private theorem chart_deriv {a p : M} {D : Set E} (hd : UniqueDiffOn ℝ D)
    (hs : D ⊆ (extChartAt I a).target) (hp : p ∈ (extChartAt I a).source)
    (hx : extChartAt I a p ∈ D) (hf : MDifferentiableAt I D₄ Y p)
    (u : TangentSpace I p) :
    fderivWithin ℝ (Y ∘ (extChartAt I a).symm) D (extChartAt I a p)
      (chartD I a p u) = mvfderiv I Y p u := by
  let C := extChartAt I a
  have ht := C.map_source hp
  have hr := extChartAt_target_subset_range a ht
  have hdf : MDifferentiableAt I D₄ Y (C.symm (C p)) := by rwa [C.left_inv hp]
  have hi := mdifferentiableWithinAt_extChartAt_symm ht
  have hdiff := (hdf.comp_mdifferentiableWithinAt _ hi).differentiableWithinAt
  have he := mfderiv_comp_mfderivWithin _ hdf hi (I.uniqueMDiffOn _ hr)
  rw [mfderivWithin_eq_fderivWithin,C.left_inv hp] at he
  rw [fderivWithin_subset (hs.trans (extChartAt_target_subset_range a)) (hd _ hx) hdiff,he]
  exact congrArg (mvfderiv I Y p)
    (DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hp) u)

include h
omit [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem local_jet_pullback
    (hU : IsOpen U) (hy : ContMDiffOn I D₄ ∞ Y U)
    (hG : Chart.IsMetricOn G V) (hm : MapsTo Y U V)
    (hi : ∀ p ∈ U, ∀ u v, g p u v = G (Y p) (mvfderiv I Y p u) (mvfderiv I Y p v))
    {p : M} (hp : p ∈ U) (j : ℕ) (v : Fin (4+j) → TangentSpace I p) :
    h.slab.metric.jet j p v =
      Chart.curvatureJet G j (Y p) (fun i => mvfderiv I Y p (v i)) := by
  obtain ⟨W,B⟩ := h.slab.metric.toSmoothMetric.representative_spec p
  let C := extChartAt I p
  have hne := (continuousOn_extChartAt_symm p (C p) (C.map_source B.source)).preimage_mem_nhdsWithin
    (hU.mem_nhds (show C.symm (C p) ∈ U by rwa [C.left_inv B.source]))
  obtain ⟨U',hU',hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne
  obtain ⟨O,hO,ho,ho'⟩ := _root_.mem_nhds_iff.mp hU'
  let D := C.target ∩ (W ∩ O)
  have hd : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_extChartAt_target p).inter (B.metric.isOpen.inter ho)
  have hx : C p ∈ D := ⟨C.map_source B.source,B.mem,ho'⟩
  have hcl : C p ∈ closure (interior D) := by
    rw [show D = (extChartAt I p).target ∩ (W ∩ O) from rfl,interior_inter,
      (B.metric.isOpen.inter ho).interior_eq]
    exact (B.metric.isOpen.inter ho).closure_inter
      ⟨extChartAt_target_subset_closure_interior hx.1,hx.2⟩
  have hm' : MapsTo C.symm D U := fun _ hz => hsub ⟨hO hz.2.2,hz.1⟩
  have hf : ContDiffOn ℝ ∞ (Y ∘ C.symm) D := contMDiffOn_iff_contDiffOn.mp
    (hy.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left) hm')
  have hd' (a : M) (ha : a ∈ C.source) (hw : C a ∈ D) (w : TangentSpace I a) :
      fderivWithin ℝ (Y ∘ C.symm) D (C a) (chartD I p a w) = mvfderiv I Y a w :=
    chart_deriv hd inter_subset_left ha hw
      ((hy.contMDiffAt (hU.mem_nhds (by simpa only [C.left_inv ha] using hm' hw))).mdifferentiableAt (by simp)) w
  have H := Propagation.jet_on_closure B.metric hG hd (fun _ hz => hz.2.1) hf
    (hm.comp hm') (by rw [h.slab.dimension]; simp) (by
      intro z hz u w
      obtain ⟨a,ha,rfl⟩ := C.surjOn hz.1
      obtain ⟨u,rfl⟩ := (chartD_invertible I ha).surjective u
      obtain ⟨w,rfl⟩ := (chartD_invertible I ha).surjective w
      rw [B.eval ha hz.2.1,hd' a ha hz,hd' a ha hz,Function.comp_apply,C.left_inv ha]
      exact hi a (by simpa only [C.left_inv ha] using hm' hz) u w)
    hx hcl j (fun i => chartD I p p (v i))
  simp_rw [hd' p B.source hx,Function.comp_apply,C.left_inv B.source] at H
  exact H

theorem local_pullback_invertible {p : M}
    (hi : ∀ u v, g p u v = G (Y p) (mvfderiv I Y p u) (mvfderiv I Y p v)) :
    (mvfderiv I Y p).IsInvertible := by
  let L := mvfderiv I Y p
  have hinj : Function.Injective L := by
    intro u v huv
    apply h.slab.metric.nondegenerate p
    ext w
    rw [hi,hi,show mvfderiv I Y p u = _ from huv]
  letI := tangent_finite I p
  letI : T2Space (TangentSpace I p) := inferInstanceAs (T2Space E)
  have he : finrank ℝ (TangentSpace I p) = finrank ℝ Target := by
    rw [tangent_finrank,h.slab.dimension]; simp
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) he).mp hinj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hs⟩).toContinuousLinearEquiv,rfl⟩

end Temporal.Space
end Curvature
