import Curvature.Registration.BranchLocal.Coordinates
import Curvature.Geometry.Temporal.Interior.Metric

/-!
# Pulling the metric through the original reference coordinates

In st:fd034-2:terminal-start the original chart need only be
relatively open in the clock side. Retain the whole source tangent
space when comparing the ambient derivatives of the metric.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

namespace CapReference
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ) {q : M} {z : Target}

theorem coordinate_frame (hz : z ∈ R.y.target) :
    ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame (R.G z).toBilinForm b 0 := by
  have h := R.y.map_target' hz
  have H := Terminal.frame_of_isometry (G := R.G) R.metric (R.coords_invertible h)
    (R.coord_metric h)
  rwa [R.y.right_inv' hz] at H

theorem coordinate_nondegenerate (hz : z ∈ R.y.target) : (R.G z).IsInvertible := by
  obtain ⟨b,hb⟩ := R.coordinate_frame hz
  apply Form.invertible_of_injective
  intro u v huv
  by_contra hn
  have hh := hb.ortho.pos (sub_ne_zero.mpr hn)
  rw [Observer.form_apply] at hh
  simp only [ContinuousLinearMap.toBilinForm_apply,map_sub (R.G z),huv,sub_self,zero_apply,mul_zero,
    add_zero,lt_self_iff_false] at hh

theorem interior_germ (hz : z ∈ interior R.y.target) :
    Coarea.ExtendsAt ∞ R.y.target z R.G := by
  have hz' := interior_subset hz
  let q := R.y.invFun z
  have ha := mem_extChartAt_source (I := I) q
  obtain ⟨φ,W,ho,hm,hφ,he⟩ := R.inverse _ hz' q ha
  obtain ⟨B,U,H⟩ := R.metric.toSmoothMetric.local_extension q q ha
  let D := interior R.y.target ∩ (W ∩ φ ⁻¹' U)
  have hd : IsOpen D := isOpen_interior.inter
    (hφ.continuousOn.isOpen_inter_preimage ho H.metric.isOpen)
  have hzd : z ∈ D := ⟨hz,hm,show φ z ∈ U from by rw [(he z hz' hm).2]; exact H.mem⟩
  let L : Target → Form Target := fun w => pullForm (fderiv ℝ φ w) (B (φ w))
  have hs : ContDiffOn ℝ ∞ L D := by
    apply (Atlas.smooth_entries_iff (finBasis ℝ Target)).mp
    intro i j
    have hc : ContDiffOn ℝ ∞ φ D := hφ.mono (fun _ hw => hw.2.1)
    have hB := H.metric.smooth.comp hc (fun _ hw => hw.2.2)
    have hD := hc.fderiv_of_isOpen hd (m := ∞) (by simp)
    exact (hB.clm_apply (hD.clm_apply contDiffOn_const)).clm_apply
      (hD.clm_apply contDiffOn_const)
  refine ⟨L,D,hd,hzd,hs,?_⟩
  rintro w ⟨hw,hwd⟩
  obtain ⟨ha',he'⟩ := he _ hw hwd.2.1
  have hh : φ =ᶠ[𝓝 w] extChartAt I q ∘ R.y.invFun :=
    (hd.eventually_mem hwd).mono fun y hy => (he y (interior_subset hy.1) hy.2.1).2
  have hψ := (R.inverse_smooth.contMDiffAt
    (mem_interior_iff_mem_nhds.mp hwd.1)).mdifferentiableAt (by simp)
  have hα : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I q) (R.y.invFun w) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hd' := hh.mfderiv_eq (I := D₄) (I' := 𝓘(ℝ,E))
  rw [mfderiv_eq_fderiv,mfderiv_comp _ hα hψ] at hd'
  have he'' (v : Target) :
      fderiv ℝ φ w v = chartD I q (R.y.invFun w) (capParamD I R.y w v) := by
    rw [capParamD,mfderivWithin_eq_mfderiv (R.target_unique w hw).uniqueMDiffWithinAt hψ]
    exact DFunLike.congr_fun hd' v
  have hv : extChartAt I q (R.y.invFun w) ∈ U := he' ▸ (show φ w ∈ U from hwd.2.2)
  ext u v
  change B (φ w) (fderiv ℝ φ w u) (fderiv ℝ φ w v) = _
  rw [he',he'',he'',H.eval ha' hv]
  rfl

theorem interior_metric : IsMetricOn R.G (interior R.y.target) := by
  refine ⟨isOpen_interior,?_,fun z _ => R.G_symm z,fun _ hz =>
    R.coordinate_nondegenerate (interior_subset hz)⟩
  apply Scalar.smooth_of_germs
  intro z hz
  obtain ⟨f,U,ho,hm,hf,he⟩ := R.interior_germ hz
  exact ⟨f,U,ho,hm,hf,fun _ h => he ⟨interior_subset h.1,h.2⟩⟩

theorem coord_pullback {G : Target → Form Target} {V : Set Target}
    (hG : IsMetricOn G V) (he : EqOn G R.G (V ∩ R.y.target))
    (hq : q ∈ R.y.source) (hv : R.y.toFun q ∈ V)
    {H₀ : E → Form E} {U : Set E} (B : MetricRepresentative I g q q H₀ U) :
    ∃ (f : E → Target) (D : Set E),
      extChartAt I q q ∈ (extChartAt I q).target ∩ D ∧ D ⊆ U ∧
      MetricPullbackOn f H₀ G ((extChartAt I q).target ∩ D) D V ∧
      ∀ a ∈ (extChartAt I q).source, extChartAt I q a ∈ D →
        a ∈ R.y.source ∧ f (extChartAt I q a) = R.y.toFun a ∧
        ∀ v, fderiv ℝ f (extChartAt I q a) (chartD I q a v) =
          mvfderiv I R.y.toFun a v := by
  obtain ⟨f,W,A⟩ := R.forward q hq q B.source
  let C := extChartAt I q
  have hne := (continuousOn_extChartAt_symm q (C q) (C.map_source B.source)).preimage_mem_nhdsWithin
    (R.source_open.mem_nhds (show C.symm (C q) ∈ R.y.source by rwa [C.left_inv B.source]))
  obtain ⟨U',hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne
  obtain ⟨O,hO,ho,hm⟩ := _root_.mem_nhds_iff.mp hU
  let D := (U ∩ O) ∩ (W ∩ f ⁻¹' V)
  have hd : IsOpen D := (B.metric.isOpen.inter ho).inter
    (A.smooth.continuousOn.isOpen_inter_preimage A.isOpen hG.isOpen)
  have hq' : f (C q) = R.y.toFun q := by
    rw [show f (C q) = _ from A.agrees _ B.source A.mem,extChartAt_model_space_eq_id]
    rfl
  have hx : ∀ a ∈ C.source, C a ∈ D →
      a ∈ R.y.source ∧ f (C a) = R.y.toFun a ∧ ∀ v,
        fderiv ℝ f (C a) (chartD I q a v) = mvfderiv I R.y.toFun a v := by
    intro a ha hw
    have hh : C.symm (C a) ∈ R.y.source := hsub ⟨hO hw.1.2,C.map_source ha⟩
    rw [C.left_inv ha] at hh
    refine ⟨hh,?_,?_⟩
    · rw [show f (C a) = _ from A.agrees _ ha hw.2.1,extChartAt_model_space_eq_id]
      rfl
    · intro v
      exact (A.deriv ha hw.2.1
        ((R.smooth.contMDiffAt (R.source_open.mem_nhds hh)).mdifferentiableAt (by simp)) v).trans
        (Temporal.Interior.chartD_apply _ _ _)
  refine ⟨f,D,⟨C.map_source B.source,⟨B.mem,hm⟩,A.mem,show f (C q) ∈ V by rwa [hq']⟩,
    fun _ hy => hy.1.1,?_,hx⟩
  refine ⟨B.metric.mono hd (fun _ hy => hy.1.1),hG,A.smooth.mono (fun _ hy => hy.2.1),
    (uniqueDiffOn_extChartAt_target q).inter hd,inter_subset_right,fun _ hy => hy.2.2.2,
    by rw [R.dimension]; simp,?_⟩
  intro x hx' u v
  obtain ⟨a,ha,rfl⟩ := C.surjOn hx'.1
  obtain ⟨u,rfl⟩ := (chartD_invertible I ha).surjective u
  obtain ⟨v,rfl⟩ := (chartD_invertible I ha).surjective v
  obtain ⟨hy,hf,hf'⟩ := hx a ha hx'.2
  have hm' : R.y.toFun a ∈ V := hf ▸ (show f (C a) ∈ V from hx'.2.2.2)
  rw [B.eval ha hx'.2.1.1,hf,hf',hf',he (show R.y.toFun a ∈ _ from ⟨hm',R.y.map_source' hy⟩),
    R.coord_metric hy]

end CapReference
end Curvature.Registration
