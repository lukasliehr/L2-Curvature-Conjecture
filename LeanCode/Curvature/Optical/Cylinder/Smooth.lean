import Curvature.Optical.Cylinder.Comparison
import Curvature.Atoms.WeakRegular.Along.Connection

/-!
# Smooth sections along the closed cylinder

For `st:first-optical:cylinder-def` the ambient derivative along the
parametrization is the same in every chart. It therefore preserves
smooth sections, including at the time caps. The connection entries
of the adapted frame are smooth functions on the closed slab.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Atoms.NullFace
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base} {F G : A.Section}

local notation "D" => domain s
local notation "R" => A.metric.toSmoothMetric.representative

set_option backward.isDefEq.respectTransparency false

theorem near (hz : z ∈ D) {a : M} (ha : A.Φ z ∈ (extChartAt I a).source) :
    ∀ᶠ y in 𝓝[D] z, A.Φ y ∈ (extChartAt I a).source :=
  (A.smooth.continuousOn z hz).eventually (extChartAt_source_mem_nhds' ha)

theorem patch_smooth (hz : z ∈ D) {a : M} (ha : A.Φ z ∈ (extChartAt I a).source) :
    ContDiffWithinAt ℝ ∞ (A.patch a) D z := (A.extension z hz a ha).regular hz

/-- The derivative along the cylinder can be computed in every ambient chart. -/
theorem full_chart (hz : z ∈ D) {a : M} {P : E → Chart.Form E} {U : Set E}
    (hG : MetricRepresentative I g a (A.Φ z) P U)
    (hF : DifferentiableWithinAt ℝ (A.components a F) D z) (V : Base) :
    chartD I a (A.Φ z) (A.full F z V) =
      Along.cov D (A.patch a) (Chart.christoffel P) V (A.components a F) z := by
  obtain ⟨W,hH⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  let q := A.Φ z
  let S := Overlap.domain I a q
  let K := Overlap.D I a q
  have hm : A.patch a z ∈ S := Overlap.mem hG.source hH.source
  have hd : DifferentiableWithinAt ℝ (A.patch a) D z :=
    (A.patch_smooth hz hG.source).differentiableWithinAt (by simp)
  have hn := (A.near hz hG.source).and (A.near hz hH.source)
  have ht : Tendsto (A.patch a) (𝓝[D] z) (𝓝[S] (A.patch a z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd.continuousWithinAt,hn.mono fun y hy => Overlap.mem hy.1 hy.2⟩
  have hk : HasFDerivWithinAt K (fderivWithin ℝ K S (A.patch a z)) S (A.patch a z) :=
    ((Overlap.smooth_D I a q).differentiableOn (by simp) _ hm).hasFDerivWithinAt
  have hc := hk.comp_of_tendsto z hd.hasFDerivWithinAt ht
  have he : A.components q F =ᶠ[𝓝[D] z] fun y => (K ∘ A.patch a) y (A.components a F y) := by
    filter_upwards [hn] with y hy
    exact (Overlap.differential hy.1 hy.2 (F y)).symm
  have hv := Overlap.connection hG hH (Along.tangent D (A.patch a) V z) (A.components a F z)
  apply (Overlap.bijective hG.source hH.source).1
  rw [Overlap.differential hG.source hH.source,A.full_map,ambient,Along.cov,
    he.fderivWithin_eq_of_mem hz,he.eq_of_nhdsWithin hz,
    fderivWithin_clm_apply (A.unique hz) hc.differentiableWithinAt hF,
    hc.fderivWithin (A.unique hz)]
  dsimp only at hv
  change _ = K (A.patch a z) (Along.cov D (A.patch a) (Chart.christoffel P) V (A.components a F) z)
  rw [Along.cov,map_add]
  change _ = _ + Overlap.D I a q (extChartAt I a (A.Φ z)) (Chart.christoffel P
    (extChartAt I a (A.Φ z)) (Along.tangent D (A.patch a) V z) (A.components a F z))
  rw [hv,← add_assoc]
  congr 1
  rw [A.patch_deriv hz hG.source,Overlap.differential hG.source hH.source,
    A.patch_deriv hz hH.source]
  rfl

/-- Smoothness of a section in the ambient charts, up to both caps. -/
def Regular (F : A.Section) : Prop :=
  ∀ z ∈ D, ContDiffWithinAt ℝ ∞ (A.components (A.Φ z) F) D z

variable {A}

theorem Regular.diff (hF : A.Regular F) (hz : z ∈ D) :
    DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D z :=
  (hF z hz).differentiableWithinAt (by simp)

theorem Regular.congr (hF : A.Regular F) (h : ∀ z ∈ D, G z = F z) : A.Regular G := fun z hz =>
  (hF z hz).congr (fun y hy => congrArg (chartD I (A.Φ z) (A.Φ y)) (h y hy))
    (congrArg (chartD I (A.Φ z) (A.Φ z)) (h z hz))

theorem Regular.add (hF : A.Regular F) (hG : A.Regular G) : A.Regular (fun y => F y + G y) :=
  fun z hz => ((hF z hz).add (hG z hz)).congr (fun _ _ => map_add _ _ _) (map_add _ _ _)

theorem Regular.smul {c : Base → ℝ} (hc : ContDiffOn ℝ ∞ c D) (hF : A.Regular F) :
    A.Regular (fun y => c y • F y) :=
  fun z hz => ((hc z hz).smul (hF z hz)).congr (fun _ _ => map_smul _ _ _) (map_smul _ _ _)

theorem Regular.neg (hF : A.Regular F) : A.Regular (fun y => -F y) :=
  fun z hz => (hF z hz).neg.congr (fun _ _ => map_neg _ _) (map_neg _ _)

theorem Regular.sub (hF : A.Regular F) (hG : A.Regular G) : A.Regular (fun y => F y - G y) :=
  fun z hz => ((hF z hz).sub (hG z hz)).congr (fun _ _ => map_sub _ _ _) (map_sub _ _ _)

theorem Regular.pair (hF : A.Regular F) (hG : A.Regular G) :
    ContDiffOn ℝ ∞ (fun y => g (A.Φ y) (F y) (G y)) D := fun z hz => by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  have hR : ContDiffWithinAt ℝ ∞ (R (A.Φ z) ∘ A.patch (A.Φ z)) D z :=
    (hU.metric.smooth.contDiffAt (hU.metric.isOpen.mem_nhds hU.mem)).comp_contDiffWithinAt z
      (A.patch_smooth hz hU.source)
  exact ((hR.clm_apply (hF z hz)).clm_apply (hG z hz)).congr_of_eventuallyEq
    ((A.patch_pair hz).mono fun y hy => (hy _ _).symm)
      ((A.patch_pair hz).self_of_nhdsWithin hz _ _).symm

variable (A)

theorem regular_restrict {Y : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y) :
    A.Regular (A.restrict Y) := fun z hz => by
  obtain ⟨P,U,hP⟩ := hY (A.Φ z) (A.Φ z) (mem_extChartAt_source _)
  exact ((hP.smooth.contDiffAt (hP.isOpen.mem_nhds hP.mem)).comp_contDiffWithinAt z
    (A.patch_smooth hz (mem_extChartAt_source _))).congr_of_eventuallyEq_of_mem
      (A.restrict_components hz hP) hz

theorem regular_push {V : Base → Base} (hV : ContDiffOn ℝ ∞ V D) :
    A.Regular (fun y => A.push y (V y)) := fun z hz => by
  have hp := A.patch_smooth hz (mem_extChartAt_source (I := I) (A.Φ z))
  refine ((hp.fderivWithin_right (ClosedData.unique A.time.1) (m := ∞) (by simp) hz).clm_apply
    (hV z hz)).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [self_mem_nhdsWithin,A.near hz (mem_extChartAt_source _)] with y hy ha
  exact (A.patch_deriv hy ha (V y)).symm

theorem regular_lift {Y : Base → X} (hY : ContDiffOn ℝ ∞ Y D) :
    A.Regular (fun y => A.lift y (Y y)) := A.regular_push (contDiffOn_const.prodMk hY)

theorem regular_identify {V : Base → Base} (hV : ContDiffOn ℝ ∞ V D) :
    A.Regular (fun y => A.identify y (V y)) :=
  ((A.regular_restrict A.N_smooth).smul (A.n_smooth.mul hV.fst)).add (A.regular_lift hV.snd)

theorem frame_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => A.frame z i) D := by
  cases i using Fin.cases with
  | zero => exact (A.n_smooth.inv fun z _ => (A.n_pos z).ne').prodMk contDiffOn_const
  | succ i => exact contDiffOn_const.prodMk (A.axes_smooth i)

theorem regular_spatialFrame (i : Fin 3) : A.Regular (A.spatialFrame i) :=
  A.regular_identify (A.frame_smooth i)

variable {A}

/-- Differentiating a smooth section along a smooth direction field. -/
theorem Regular.full (hF : A.Regular F) {V : Base → Base} (hV : ContDiffOn ℝ ∞ V D) :
    A.Regular (fun y => A.full F y (V y)) := fun z hz => by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  have hp := A.patch_smooth hz hU.source
  have hu := ClosedData.unique (E := X) A.time.1
  have hΓ : ContDiffWithinAt ℝ ∞ (Chart.christoffel (R (A.Φ z)) ∘ A.patch (A.Φ z)) D z :=
    (hU.metric.smooth_christoffel.contDiffAt (hU.metric.isOpen.mem_nhds hU.mem)).comp_contDiffWithinAt
      z hp
  have h := (((hF z hz).fderivWithin_right hu (m := ∞) (by simp) hz).clm_apply (hV z hz)).add
    ((hΓ.clm_apply ((hp.fderivWithin_right hu (m := ∞) (by simp) hz).clm_apply (hV z hz))).clm_apply
      (hF z hz))
  refine h.congr_of_eventuallyEq_of_mem ?_ hz
  have hd : ∀ᶠ y in 𝓝[D] z, ContDiffWithinAt ℝ 1 (A.components (A.Φ z) F) D y := by
    simpa only [insert_eq_of_mem hz] using ((hF z hz).of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [self_mem_nhdsWithin,A.near hz hU.source,
    hp.continuousWithinAt.eventually (hU.metric.isOpen.mem_nhds hU.mem),hd] with y hy ha hw hf
  exact A.full_chart hy ⟨ha,hw,hU.metric,hU.agrees⟩ (hf.differentiableWithinAt (by simp)) (V y)

theorem Regular.project (hF : A.Regular F) : A.Regular (fun y => A.project (A.Φ y) (F y)) :=
  hF.add ((A.regular_restrict A.T_smooth).smul (hF.pair (A.regular_restrict A.T_smooth)))

theorem Regular.nablaE (hF : A.Regular F) {V : Base → Base} (hV : ContDiffOn ℝ ∞ V D) :
    A.Regular (fun y => A.nablaE F y (V y)) :=
  (hF.full hV).project.congr fun _ hz => A.nablaE_full hz F _

variable (A)

/-- The entries of the spatial connection in the adapted frame. -/
theorem omega_smooth {V : Base → Base} (hV : ContDiffOn ℝ ∞ V D) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => A.omega z (V z) i j) D :=
  ((A.regular_spatialFrame i).nablaE hV).pair (A.regular_spatialFrame j)

theorem omega_skew (hz : z ∈ D) (V : Base) (i j : Fin 3) :
    A.omega z V i j = -A.omega z V j i := by
  have hs (l : Fin 3) := (A.regular_spatialFrame l).diff hz
  have h := A.pairing hz (hs i) (hs j) V
  have he : ∀ y ∈ D, g (A.Φ y) (A.spatialFrame i y) (A.spatialFrame j y) =
      (fun _ => if i = j then (1:ℝ) else 0) y := fun y hy => A.spatialFrame_ortho hy i j
  have ht (l : Fin 3) : g (A.Φ z) (A.T (A.Φ z)) (A.spatialFrame l z) = 0 :=
    A.identify_spatial hz _
  rw [fderivWithin_congr he (he z hz),fderivWithin_const_apply,zero_apply,
    A.metric.symm (A.Φ z) (A.spatialFrame i z)] at h
  rw [omega,omega,A.nablaE_pairing hz _ _ (ht j),A.nablaE_pairing hz _ _ (ht i)]
  exact eq_neg_of_add_eq_zero_left h.symm

end Curvature.Optical.Cylinder.Data
