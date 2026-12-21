import Curvature.Einstein.Cap.Basic

/-!
# Smooth normalized boundary normals

For Proposition 27.26 use the inward coordinate covector and the
specified common sign. No smoothness assumption on the initial
pointwise normal is necessary.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

namespace Face
open Chart

variable [IsManifold S ∞ N] (A : Face N M ε)

omit [IsManifold S ∞ N] in
theorem tangent_zero {p : N} {a : M} (ha : A.j p ∈ (extChartAt R a).source)
    (u : TangentSpace S p) :
    chartD R a (A.j p) (mfderiv S R A.j p u) 0 = 0 := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hj := A.smooth.mdifferentiable (by simp) p
  have hc : MDifferentiableAt R 𝓘(ℝ,X) (extChartAt R a) (A.j p) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source R])
  have hl := L.differentiableAt.mdifferentiableAt (x := extChartAt R a (A.j p))
  have he : L ∘ (extChartAt R a) ∘ A.j =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' ha)]
      with q hq using A.first_zero q hq
  have hd := he.mfderiv_eq (I := S) (I' := 𝓘(ℝ,ℝ))
  erw [mfderiv_comp (f := extChartAt R a ∘ A.j) p hl (hc.comp p hj),mfderiv_comp p hc hj,
    mfderiv_eq_fderiv,L.fderiv,mfderiv_const] at hd
  exact DFunLike.congr_fun hd u

theorem decompose (p : N) (w : TangentSpace R (A.j p)) :
    ∃ (v : TangentSpace S p) (c : ℝ), mfderiv S R A.j p v + c • A.T p = w := by
  letI := tangent_finite S p
  letI := tangent_finite R (A.j p)
  let L := (mfderiv S R A.j p).toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ (A.T p))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨v,c⟩ hv
    change mfderiv S R A.j p v + c • A.T p = 0 at hv
    have hc := congrArg (A.g (A.j p) (A.T p)) hv
    rw [map_add,A.normal,map_smul,A.unit,smul_eq_mul,map_zero] at hc
    have he : c = 0 := by linarith
    rw [he,zero_smul,add_zero] at hv
    exact Prod.ext (A.immersion p (hv.trans (map_zero _).symm)) he
  have hd : finrank ℝ (TangentSpace S p × ℝ) = finrank ℝ (TangentSpace R (A.j p)) := by
    rw [finrank_prod,tangent_finrank,tangent_finrank,finrank_self]
    simp [Space,Sobolev.Domain]
  obtain ⟨⟨v,c⟩,he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) hd).mp hi w
  exact ⟨v,c,he⟩

theorem conormal {p : N} {a : M} (ha : A.j p ∈ (extChartAt R a).source) :
    let L : X →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    let b := chartD R a (A.j p) (A.T p) 0
    L.comp (chartD R a (A.j p)) = A.g (A.j p) ((-b) • A.T p) := by
  intro L b
  ext w
  obtain ⟨v,c,rfl⟩ := A.decompose p w
  rw [map_smul (A.g _),smul_apply,map_add (A.g _ _),A.normal,map_smul,A.unit]
  rw [ContinuousLinearMap.comp_apply,map_add,map_smul,map_add,map_smul]
  change chartD R a (A.j p) (mfderiv S R A.j p v) 0 + c * b = -b * (0 + c * (-1))
  rw [A.tangent_zero ha]
  ring

theorem normal_smooth (a : M) :
    ContMDiffOn S 𝓘(ℝ,X) ∞ (fun p => chartD R a (A.j p) (A.T p))
      (A.j ⁻¹' (extChartAt R a).source) := by
  intro p ha
  change A.j p ∈ (extChartAt R a).source at ha
  obtain ⟨G,U,B⟩ := A.metric.local_extension (A.j p) a ha
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let Y := fun x => (G x).inverse L
  let r := fun x => -G x (Y x) (Y x)
  let χ := extChartAt R a
  let b := fun q => chartD R a (A.j q) (A.T q) 0
  have he (q : N) (hq : A.j q ∈ χ.source) (hu : χ (A.j q) ∈ U) :
      Y (χ (A.j q)) = -b q • chartD R a (A.j q) (A.T q) ∧ r (χ (A.j q)) = (b q)^2 := by
    have B' : MetricRepresentative R A.g a (A.j q) G U := ⟨hq,hu,B.metric,B.agrees⟩
    have hy : Y (χ (A.j q)) = -b q • chartD R a (A.j q) (A.T q) := by
      unfold Y χ
      rw [← A.metric.toSmoothMetric.inverse_map B' L]
      have h := A.conormal hq
      dsimp only at h
      rw [show L.comp (chartD R a (A.j q)) = A.g (A.j q) (-b q • A.T q) from h,
        (A.metric.invertible _).inverse_apply_self,map_smul]
    refine ⟨hy,?_⟩
    unfold r
    rw [hy,map_smul (G _),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,B.eval hq hu,A.unit]
    ring
  have hp : b p ≠ 0 := right_ne_zero_of_mul (A.inward p a ha).ne'
  have hr : 0 < r (χ (A.j p)) := (he p ha B.mem).2.symm ▸ sq_pos_of_ne_zero hp
  have hY : ContDiffAt ℝ ∞ Y (χ (A.j p)) :=
    (B.metric.smooth_inverse.contDiffAt (B.metric.isOpen.mem_nhds B.mem)).clm_apply contDiffAt_const
  have hR : ContDiffAt ℝ ∞ r (χ (A.j p)) :=
    (((B.metric.smooth.contDiffAt (B.metric.isOpen.mem_nhds B.mem)).clm_apply hY).clm_apply hY).neg
  have hZ : ContDiffAt ℝ ∞ (fun y => (-ε * (Real.sqrt (r y))⁻¹) • Y y) (χ (A.j p)) :=
    (contDiffAt_const.mul ((hR.sqrt hr.ne').inv (Real.sqrt_pos.mpr hr).ne')).smul hY
  have hc : ContMDiffAt R 𝓘(ℝ,X) ∞ χ (A.j p) :=
    contMDiffOn_extChartAt.contMDiffAt
      ((chartAt Half a).open_source.mem_nhds (by rwa [← extChartAt_source R]))
  have hj := A.smooth p
  apply ContMDiffAt.contMDiffWithinAt
  apply (hZ.contMDiffAt.comp p (hc.comp p hj)).congr_of_eventuallyEq
  filter_upwards [hj.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' ha),
    (hc.comp p hj).continuousAt.preimage_mem_nhds (B.metric.isOpen.mem_nhds B.mem)] with q hq hu
  have hq' : 0 < ε * b q := A.inward q a hq
  have hab : |b q| = ε * b q := by
    have hε : |ε| = 1 := by rcases A.sign with h|h <;> simp [h]
    simpa only [abs_mul,hε,one_mul] using abs_of_pos hq'
  have H := he q hq hu
  simp only [Function.comp_apply]
  rw [H.1,H.2,Real.sqrt_sq_eq_abs,hab,smul_smul,
    show -ε * (ε*b q)⁻¹ * -b q = 1 by
      rw [show -ε * (ε*b q)⁻¹ * -b q = (ε*b q) * (ε*b q)⁻¹ by ring,mul_inv_cancel₀ hq'.ne'],
    one_smul]

theorem spacelike : Hypersurface.Spacelike (E := Space) A.g A.j A.T A.o :=
  ⟨by simp [Space,Sobolev.Domain],by simp,A.atlas,A.metric,A.embedding,A.smooth,A.positive,
    A.normal_smooth,A.unit,A.normal,A.future⟩

end Face
end Curvature.Einstein.Cap
