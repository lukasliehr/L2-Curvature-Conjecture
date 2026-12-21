import Curvature.Registration.HitTangency.Chart
import Curvature.Registration.HitHeight.Coordinates
import Curvature.DivCurl.Extension.Collar

/-!
# A centred coordinate patch in the smooth normal product

For `st:P0-match:causal:local`, work strictly inside the source time
interval. Centre both the real time coordinate and the spatial chart
at the contact point. The time column is the normal velocity, so the
time axis of the common model metric is timelike.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.HitTangency

open Harmonic (X)
open Temporal (Leaf)
open Sobolev (axis)
open Einstein (spacetime point)
open Curvature.Graph (MetricField)

local notation "Y" => Einstein.X
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Y)
local notation "R" => (𝓡∂ 4)

def shift (r : ℝ) (z : X) (q : Y) := (r,z) + spacetime.symm q

theorem shift_apply (r : ℝ) (z : X) (u : ℝ) (y : X) :
    shift r z (point u y) = (r+u,z+y) := by
  change (r,z) + spacetime.symm (spacetime (u,y)) = _
  rw [spacetime.symm_apply_apply]
  rfl

theorem shift_smooth (r : ℝ) (z : X) : ContDiff ℝ ∞ (shift r z) :=
  contDiff_const.add spacetime.symm.contDiff

theorem shift_deriv (r : ℝ) (z : X) (q : Y) :
    fderiv ℝ (shift r z) q = spacetime.symm.toContinuousLinearMap :=
  (spacetime.symm.hasFDerivAt.const_add (r,z)).fderiv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold R ∞ M] [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField R M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D R J g t ι F) {χ : OpenPartialHomeomorph D.M X}
    {r b : ℝ} {x : D.M}

def centered {L : Type*} [TopologicalSpace L] (F : ℝ × L → M)
    (χ : OpenPartialHomeomorph L X) (r : ℝ) (z : X) : Y → M :=
  Temporal.inLabels F χ ∘ shift r z

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold R ∞ M]
    [T2Space M] [SecondCountableTopology M] in
theorem centered_apply (F : ℝ × D.M → M) (χ : OpenPartialHomeomorph D.M X)
    (r : ℝ) (z : X) (v : ℝ) (y : X) :
    centered F χ r z (point v y) = F (r+v,χ.symm (z+y)) := by
  rw [centered,Function.comp_apply,shift_apply]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold R ∞ M]
    [T2Space M] [SecondCountableTopology M] in
theorem centered_zero (F : ℝ × D.M → M) (hr : ℝ) (hx : x ∈ χ.source) :
    centered F χ hr (χ x) 0 = F (hr,x) := by
  simp only [centered,Function.comp_apply,shift,map_zero,add_zero,Temporal.inLabels,χ.left_inv hx]

include d in
theorem product_patch (hd : d.Smooth) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hχ : χ ∈ maximalAtlas S ∞ D.M) (hx : x ∈ χ.source) (hr : r ∈ Ioo 0 b) :
    ∃ G : MetricField, ∃ O : Set Y, 0 ∈ O ∧ MetricMap G O g (centered F χ r (χ x)) ∧
      ∀ y ∈ O, G y (axis 0) (axis 0) < 0 := by
  let a := F (r,x)
  let Z := centered F χ r (χ x)
  let L := shift r (χ x)
  let P := (d.smooth_product hd).2.1
  have ha := mem_extChartAt_source («I» := R) a
  obtain ⟨C,hC⟩ := P.chart χ hχ r (hJ (Ioo_subset_Icc_self hr)) x hx a ha
  obtain ⟨B,V,hB⟩ := P.metric.toSmoothMetric.local_extension a a ha
  let φ := C.f ∘ L
  let O := L ⁻¹' ((Ioo 0 b ×ˢ χ.target) ∩ (C.D ∩ C.f ⁻¹' V))
  have ho : IsOpen O := ((isOpen_Ioo.prod χ.open_target).inter
    (C.smooth.continuousOn.isOpen_inter_preimage C.isOpen hB.metric.isOpen)).preimage
      (shift_smooth r (χ x)).continuous
  have h₀ : (0:Y) ∈ O := by
    have hl : L 0 = (r,χ x) := by simp only [L,shift,map_zero,add_zero]
    rw [mem_preimage,hl]
    refine ⟨⟨hr,χ.map_source hx⟩,hC,?_⟩
    rw [mem_preimage,C.agrees r (hJ (Ioo_subset_Icc_self hr)) x hx hC]
    exact hB.mem
  have hφ : ContDiffOn ℝ ∞ φ O :=
    C.smooth.comp (shift_smooth r (χ x)).contDiffOn fun _ h => h.2.1
  have hJ' {q} (hq : q ∈ O) : (L q).1 ∈ J.carrier := hJ (Ioo_subset_Icc_self hq.1.1)
  have hD (q) (hq : q ∈ O) :
      fderiv ℝ φ q = (fderiv ℝ C.f (L q)).comp spacetime.symm.toContinuousLinearMap := by
    rw [show φ = C.f ∘ L from rfl, fderiv_comp _
      ((C.smooth.contDiffAt (C.isOpen.mem_nhds hq.2.1)).differentiableAt (by simp))
      ((shift_smooth _ _).differentiable (by simp) _),shift_deriv]
  have hi (q) (hq : q ∈ O) : (fderiv ℝ φ q).IsInvertible := by
    rw [hD q hq]
    exact (C.invertible _ ⟨⟨hJ' hq,hq.1.2⟩,hq.2.1⟩).comp ⟨spacetime.symm,rfl⟩
  have hp := DivCurl.Collar.pullback_on (φ := φ) rfl hB.metric ho hφ
    (fun _ h => h.2.2) hi
  have hs : ContMDiffOn A R ∞ Z O := by
    intro q hq
    have h := WaveHit.product_smoothAt d hd hJ hχ (χ.map_target hq.1.2) hq.1.1
    rw [χ.right_inv hq.1.2] at h
    exact (h.comp q ((shift_smooth r (χ x)).contMDiff q)).contMDiffWithinAt
  have hv (q) (hq : q ∈ O) : Z q ∈ (extChartAt R a).source ∧
      φ q = extChartAt R a (Z q) ∧ fderiv ℝ φ q (axis 0) =
        chartD R a (Z q) (normalVelocity R g t (Z q)) := by
    have hq' := χ.map_target hq.1.2
    have hL : ((L q).1,χ (χ.symm (L q).2)) ∈ C.D := by
      rw [χ.right_inv hq.1.2]
      exact hq.2.1
    have hm := C.agrees _ (hJ' hq) _ hq' hL
    have ht := C.time_deriv P (hJ' hq) hq' hL
    rw [χ.right_inv hq.1.2] at hm ht
    refine ⟨C.maps _ (hJ' hq) _ hq' hL,hm,?_⟩
    rw [hD q hq,ContinuousLinearMap.comp_apply,← Einstein.spacetime_time]
    change fderiv ℝ C.f (L q) (spacetime.symm (spacetime (1,0))) = _
    rw [spacetime.symm_apply_apply]
    exact ht
  refine ⟨_,O,h₀,⟨hp.source,hs,?_⟩,?_⟩
  · intro q hq u v
    obtain ⟨hm,he,_⟩ := hv q hq
    have heq : φ =ᶠ[𝓝 q] extChartAt R a ∘ Z :=
      (ho.eventually_mem hq).mono fun _ hz => (hv _ hz).2.1
    have hd := (hs.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)
    have hV : φ q ∈ V := hq.2.2
    rw [he] at hV
    rw [hp.metric q hq,he,heq.fderiv_eq (𝕜 := ℝ),chart_deriv hd hm,chart_deriv hd hm]
    exact hB.eval hm hV _ _
  · intro q hq
    obtain ⟨hm,he,ht⟩ := hv q hq
    have hV : φ q ∈ V := hq.2.2
    rw [he] at hV
    rw [hp.metric q hq,he,ht,hB.eval hm hV,normalVelocity,map_smul (g _),smul_apply,
      map_smul,normal_unit (P.timelike _),smul_eq_mul,smul_eq_mul]
    have hn := lapse_pos (P.timelike (Z q))
    nlinarith [sq_pos_of_pos hn]

end Curvature.Registration.HitTangency
