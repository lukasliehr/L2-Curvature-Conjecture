import Curvature.DivCurl.Recovery.Slots
import Curvature.Introduction.Size.Jets

/-!
# Smooth spatial restrictions of the ambient jets

For `st:a21-intrinsic-recovery:bounds` choose a single ambient
representative near each image point. Its curvature jet, normal
components and the differential of the embedding are evaluated
in the same chart. This also covers a hypersurface in a face.
-/

open Filter Module MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

open Tensor.WeightedContractions
local notation "I" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem smooth_evaluation {s : ℕ} {O : Set E} {B : E → F [×s]→L[ℝ] ℝ}
    {v : E → Fin s → F} (hB : ContDiffOn ℝ ∞ B O)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun x => v x i) O) :
    ContDiffOn ℝ ∞ (fun x => B x (v x)) O := by
  induction s with
  | zero =>
    let w : Fin 0 → F := Fin.elim0
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => F) ℝ w).contDiff.comp_contDiffOn
      hB).congr fun x _ => congrArg (B x) (Subsingleton.elim _ _)
  | succ n ih =>
    let L : (F [×(n + 1)]→L[ℝ] ℝ) →L[ℝ] F →L[ℝ] (F [×n]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => F)
        ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have hh := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F [×(n+1)]→L[ℝ] ℝ)
      (F := F →L[ℝ] (F [×n]→L[ℝ] ℝ)) L).comp_contDiffOn hB
    have hc : ContDiffOn ℝ ∞ (fun x => (B x).curryLeft (v x 0)) O := by
      exact hh.clm_apply (hv 0)
    refine (ih (v := fun x => Fin.tail (v x)) hc (fun i => hv i.succ)).congr ?_
    intro x _
    rw [ContinuousMultilinearMap.curryLeft_apply,Fin.cons_self_tail]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)

theorem U_regular (a : ℕ) (τ : Finset (Fin (4+a))) :
    Tensor.RegularOn b ∞ (h.U a τ) univ := by
  letI := FiniteDimensional.complete ℝ F
  intro χ hχ l k
  rw [preimage_univ,inter_univ]
  rw [show l = Fin.elim0 from Subsingleton.elim _ _]
  apply χ.open_target.contDiffOn_iff.mpr
  intro x hx
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  obtain ⟨G,V,A⟩ := h.ambient.local_extension (j p) (j p) (mem_extChartAt_source _)
  let f := position J j χ (j p)
  let n := normalCoord J T χ (j p)
  let O := patch J j χ (j p) ∩ f ⁻¹' V
  have hf : ContDiffOn ℝ ∞ f (patch J j χ (j p)) := h.position_smooth hχ _
  have hn : ContDiffOn ℝ ∞ n (patch J j χ (j p)) := h.normalCoord_smooth hχ _
  have ho := h.patch_open χ (j p)
  have hO : IsOpen O := hf.continuousOn.isOpen_inter_preimage ho A.metric.isOpen
  have hx : χ p ∈ O :=
    ⟨mem_patch hp A.source, by change position J j χ (j p) (χ p) ∈ V; rw [position_apply hp]; exact A.mem⟩
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
    (hf.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).mono inter_subset_left
  let v := fun y => arguments τ (n y) (fderiv ℝ f y).toLinearMap (b ∘ k)
  have hv (i) : ContDiffOn ℝ ∞ (fun y => v y i) O := by
    obtain ⟨i,rfl⟩ := (slotOrder τ).surjective i
    cases i with
    | inl i =>
      simp only [v,arguments,Equiv.symm_apply_apply,Sum.elim_inl]
      exact hn.mono inter_subset_left
    | inr i =>
      simp only [v,arguments,Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_apply]
      exact hdf.clm_apply contDiffOn_const
  have hu := smooth_evaluation (v := v) ((A.metric.smooth_curvatureJet a).comp
    (s := O) (hf.mono inter_subset_left) inter_subset_right) hv
  apply (hu.contDiffAt (hO.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hx] with y hy
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hy.1.1
  have ha : j q ∈ (extChartAt J (j p)).source := by
    have H : j (χ.symm (χ q)) ∈ (extChartAt J (j p)).source := hy.1.2
    rwa [χ.left_inv hq] at H
  have hV : extChartAt J (j p) (j q) ∈ V := by rw [← position_apply (J := J) hq]; exact hy.2
  letI := tangent_finite I q
  letI := tangent_finite J (j q)
  rw [Tensor.inChart_apply b hχ hq,U,temporal_components,h.W_apply]
  change h.ambient.jet a (j q) _ = _
  rw [h.ambient.jet_on h.atlas A a ha hV]
  change _ = Chart.curvatureJet G a (position J j χ (j p) (χ q)) (v (χ q))
  rw [position_apply hq]
  apply congrArg (Chart.curvatureJet G a (extChartAt J (j p) (j q)))
  funext i
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective i
  cases i with
  | inl i =>
    simp only [v,arguments,Equiv.symm_apply_apply,Sum.elim_inl,n,normalCoord_apply hq]
  | inr i =>
    simp only [v,arguments,Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_apply]
    have hh := h.position_deriv hχ hq ha (Atlas.coordinateBasis hχ hq b (k i))
    rw [Atlas.coordinateBasis_apply,ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh.symm

theorem u_continuous (a : ℕ) : Continuous (h.u a) :=
  continuous_finsetSum _ fun τ _ => h.spatial.continuous_tensorNorm_regular
    (h.U_regular (finBasis ℝ E) a τ).coarea

end Curvature.DivCurl.MaximalVacuum
