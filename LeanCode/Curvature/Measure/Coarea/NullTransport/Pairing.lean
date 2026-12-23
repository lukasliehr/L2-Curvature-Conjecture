import Curvature.Geometry.Connection
import Curvature.Geometry.Optical.Trace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The metric along the flow of a field, up to the faces

For `sc:coarea:area-transport`. A map `Ψ` on a set with dense interior
satisfies `∂_τ Ψ = Y ∘ Ψ`. The mixed second derivatives within the set are
symmetric and the connection is metric, so that
`∂_τ g(∂_aΨ,∂_bΨ) = g(D_{∂_aΨ} Y,∂_bΨ) + g(∂_aΨ,D_{∂_bΨ} Y)`
also at the included endpoints. The trace of a screen form is the trace of its
matrix against the inverse Gram matrix of any basis.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

section Trace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {s : Optical.Screen V}

/-- The trace of a screen form in an arbitrary basis of the screen. -/
theorem Optical.Screen.Valid.trace_gram (h : s.Valid) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Basis ι ℝ s.plane) (F : Tensor V 0 2) :
    s.trace F = ((Matrix.of fun i j => s.flat (c i) (c j))⁻¹ *
      Matrix.of fun i j => Optical.bilinear F (c i) (c j)).trace := by
  obtain ⟨e,he⟩ := h.ortho
  let P := e.toMatrix c
  let Q := c.toMatrix e
  let A := Matrix.of fun i j => Optical.bilinear F (e i) (e j)
  have hQP : Q * P = 1 := c.toMatrix_mul_toMatrix_flip e
  have hPQ : P * Q = 1 := e.toMatrix_mul_toMatrix_flip c
  have hx (i : ι) : (c i : V) = ∑ k, P k i • (e k : V) := by
    have := congrArg s.plane.subtype (e.sum_repr (c i))
    simp only [map_sum,map_smul,Submodule.subtype_apply] at this
    exact this.symm
  have hg : (Matrix.of fun i j => s.flat (c i) (c j)) = P.transpose * P := by
    ext i j
    have hk (k l) : s.flat (e k) (e l) = if k = l then 1 else 0 := he k l
    rw [Matrix.of_apply,hx i,hx j,Matrix.mul_apply]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hk,smul_eq_mul,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hF : (Matrix.of fun i j => Optical.bilinear F (c i) (c j)) = P.transpose * A * P := by
    ext i j
    rw [Matrix.of_apply,hx i,hx j,Matrix.mul_apply]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,A,Matrix.of_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hi : (P.transpose * P)⁻¹ = Q * Q.transpose := by
    apply Matrix.inv_eq_right_inv
    calc P.transpose * P * (Q * Q.transpose) = P.transpose * (P * Q) * Q.transpose := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPQ,Matrix.mul_one,← Matrix.transpose_mul,hQP,Matrix.transpose_one]
  have ht : s.trace F = A.trace := h.trace_sum he F
  rw [hg,hF,hi,ht]
  calc A.trace = (P * Q * A).trace := by rw [hPQ,Matrix.one_mul]
    _ = (Q * A * P).trace := by rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
    _ = (Q * (P * Q).transpose * A * P).trace := by rw [hPQ,Matrix.transpose_one,Matrix.mul_one]
    _ = _ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]

end Trace

namespace Coarea
open Chart

section Coordinates

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {G : E → Form E} {U : Set E} {X : E → E}
    {ψ : Q → E} {s : Set Q} {z τ : Q}

omit [FiniteDimensional ℝ E] in
theorem flow_pairing (hG : IsMetricOn G U) (hs : UniqueDiffOn ℝ s) (hz : z ∈ s)
    (hc : z ∈ closure (interior s)) (hψ : ContDiffWithinAt ℝ ∞ ψ s z) (hU : ψ z ∈ U)
    (hX : DifferentiableAt ℝ X (ψ z)) (hv : ∀ᶠ w in 𝓝[s] z, fderivWithin ℝ ψ s w τ = X (ψ w))
    (a b : Q) :
    ∃ F : Q →L[ℝ] ℝ, HasFDerivWithinAt
      (fun w => G (ψ w) (fderivWithin ℝ ψ s w a) (fderivWithin ℝ ψ s w b)) F s z ∧
      F τ = G (ψ z) (fderiv ℝ X (ψ z) (fderivWithin ℝ ψ s z a) +
          christoffel G (ψ z) (fderivWithin ℝ ψ s z a) (X (ψ z))) (fderivWithin ℝ ψ s z b) +
        G (ψ z) (fderivWithin ℝ ψ s z a) (fderiv ℝ X (ψ z) (fderivWithin ℝ ψ s z b) +
          christoffel G (ψ z) (fderivWithin ℝ ψ s z b) (X (ψ z))) := by
  let A := fderivWithin ℝ ψ s
  let A' := fderivWithin ℝ A s z
  have hψ' : HasFDerivWithinAt ψ (A z) s z :=
    (hψ.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hA : HasFDerivWithinAt A A' s z :=
    ((hψ.fderivWithin_right hs (m := ∞) (by simp) hz).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have hsym (v w : Q) : A' v w = A' w v :=
    hψ.isSymmSndFDerivWithinAt
      (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) hs hc hz v w
  have hap (w : Q) : HasFDerivWithinAt (fun y => A y w) (A'.flip w) s z := by
    have := hA.clm_apply (hasFDerivWithinAt_const w z s)
    simpa using this
  have hτ (w : Q) : A' τ w = fderiv ℝ X (ψ z) (A z w) := by
    have h₁ : HasFDerivWithinAt (fun y => X (ψ y)) ((fderiv ℝ X (ψ z)).comp (A z)) s z :=
      hX.hasFDerivAt.comp_hasFDerivWithinAt z hψ'
    have h₂ := h₁.congr_of_eventuallyEq hv (hv.self_of_nhdsWithin hz)
    have h₃ := (hs z hz).eq (hap τ) h₂
    rw [hsym]
    exact DFunLike.congr_fun h₃ w
  have hGd : HasFDerivWithinAt (fun w => G (ψ w)) ((fderiv ℝ G (ψ z)).comp (A z)) s z :=
    ((hG.smooth.contDiffAt (hG.isOpen.mem_nhds hU)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z hψ'
  have hd := (hGd.clm_apply (hap a)).clm_apply (hap b)
  refine ⟨_,hd,?_⟩
  have h₀ : A z τ = X (ψ z) := hv.self_of_nhdsWithin hz
  have hcomp := hG.compatible hU (X (ψ z)) (A z a) (A z b)
  rw [hG.christoffel_symm hU (X (ψ z)) (A z a),hG.christoffel_symm hU (X (ψ z)) (A z b)] at hcomp
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,h₀,hτ,
    map_add,hcomp]
  change _ = G (ψ z) (fderiv ℝ X (ψ z) (A z a)) (A z b) + _ +
    (G (ψ z) (A z a) (fderiv ℝ X (ψ z) (A z b)) + _)
  ring

end Coordinates

section Manifold

variable {E H M Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Ψ : Q → M} {s : Set Q} {z τ : Q}

local notation "D" => 𝓘(ℝ,Q)

omit [FiniteDimensional ℝ E] in
theorem chart_derivative (hs : UniqueDiffOn ℝ s) (hΨ : ContMDiffOn D I ∞ Ψ s) (a : M) {w : Q}
    (hw : w ∈ s) (ha : Ψ w ∈ (extChartAt I a).source) (v : Q) :
    fderivWithin ℝ (extChartAt I a ∘ Ψ) s w v =
      chartD I a (Ψ w) (mfderivWithin D I Ψ s w v) := by
  have h₁ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) (Ψ w) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at ha)
  have h₂ := (hΨ w hw).mdifferentiableWithinAt (by simp)
  have hu := (hs w hw).uniqueMDiffWithinAt
  have h₃ := mfderiv_comp_mfderivWithin w h₁ h₂ hu
  rw [mfderivWithin_eq_fderivWithin] at h₃
  exact DFunLike.congr_fun h₃ v

/-- The metric coefficients of a smooth map are smooth. -/
theorem pullback_regular (hg : SmoothMetric I g) (hs : UniqueDiffOn ℝ s)
    (hΨ : ContMDiffOn D I ∞ Ψ s) (a b : Q) :
    ContDiffOn ℝ ∞ (fun w => g (Ψ w) (mfderivWithin D I Ψ s w a)
      (mfderivWithin D I Ψ s w b)) s := by
  intro z hz
  obtain ⟨U,A⟩ := hg.representative_spec (Ψ z)
  let χ := extChartAt I (Ψ z)
  let ψ := χ ∘ Ψ
  have hψ : ContDiffWithinAt ℝ ∞ ψ s z := by
    have h₁ : ContMDiffAt I 𝓘(ℝ,E) ∞ χ (Ψ z) := contMDiffAt_extChartAt
    exact (h₁.comp_contMDiffWithinAt z (hΨ z hz)).contDiffWithinAt
  have hsrc : ∀ᶠ w in 𝓝[s] z, Ψ w ∈ χ.source :=
    (hΨ z hz).continuousWithinAt (extChartAt_source_mem_nhds (I := I) (Ψ z))
  have hU : ∀ᶠ w in 𝓝[s] z, ψ w ∈ U :=
    hψ.continuousWithinAt (A.metric.isOpen.mem_nhds A.mem)
  have hG : ContDiffWithinAt ℝ ∞ (fun w => hg.representative (Ψ z) (ψ w)) s z :=
    (A.metric.smooth.contDiffAt (A.metric.isOpen.mem_nhds A.mem)).comp_contDiffWithinAt z hψ
  have hd := hψ.fderivWithin_right hs (m := ∞) (by simp) hz
  have hE : (fun w => g (Ψ w) (mfderivWithin D I Ψ s w a) (mfderivWithin D I Ψ s w b))
      =ᶠ[𝓝[s] z] fun w => hg.representative (Ψ z) (ψ w) (fderivWithin ℝ ψ s w a)
        (fderivWithin ℝ ψ s w b) := by
    filter_upwards [hsrc,hU,self_mem_nhdsWithin] with w h₂ h₃ h₄
    rw [chart_derivative hs hΨ (Ψ z) h₄ h₂,chart_derivative hs hΨ (Ψ z) h₄ h₂]
    exact (A.eval h₂ h₃ _ _).symm
  exact ((hG.clm_apply (hd.clm_apply contDiffWithinAt_const)).clm_apply
    (hd.clm_apply contDiffWithinAt_const)).congr_of_eventuallyEq hE (hE.self_of_nhdsWithin hz)

/-- The derivative of the metric of a map along the flow of a smooth field. -/
theorem flow_metric (hg : SmoothMetric I g) {Y : ∀ p : M, TangentSpace I p}
    (hY : SmoothField I Y) (hs : UniqueDiffOn ℝ s) (hz : z ∈ s) (hc : z ∈ closure (interior s))
    (hΨ : ContMDiffOn D I ∞ Ψ s)
    (hv : ∀ᶠ w in 𝓝[s] z, mfderivWithin D I Ψ s w τ = Y (Ψ w)) (a b : Q) :
    ∃ F : Q →L[ℝ] ℝ, HasFDerivWithinAt (fun w => g (Ψ w) (mfderivWithin D I Ψ s w a)
        (mfderivWithin D I Ψ s w b)) F s z ∧
      F τ = g (Ψ z) (hg.vectorDerivative Y (Ψ z) (mfderivWithin D I Ψ s z a))
          (mfderivWithin D I Ψ s z b) +
        g (Ψ z) (mfderivWithin D I Ψ s z a)
          (hg.vectorDerivative Y (Ψ z) (mfderivWithin D I Ψ s z b)) := by
  obtain ⟨U,A⟩ := hg.representative_spec (Ψ z)
  obtain ⟨X,O,B⟩ := hY (Ψ z) (Ψ z) A.source
  let χ := extChartAt I (Ψ z)
  let ψ := χ ∘ Ψ
  have hcψ : ContDiffWithinAt ℝ ∞ ψ s z := by
    have h₁ : ContMDiffAt I 𝓘(ℝ,E) ∞ χ (Ψ z) := contMDiffAt_extChartAt
    exact (h₁.comp_contMDiffWithinAt z (hΨ z hz)).contDiffWithinAt
  have hsrc : ∀ᶠ w in 𝓝[s] z, Ψ w ∈ χ.source :=
    (hΨ z hz).continuousWithinAt (extChartAt_source_mem_nhds (I := I) (Ψ z))
  have hU : ∀ᶠ w in 𝓝[s] z, ψ w ∈ U ∩ O :=
    hcψ.continuousWithinAt ((A.metric.isOpen.inter B.isOpen).mem_nhds ⟨A.mem,B.mem⟩)
  have hX := (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have hv' : ∀ᶠ w in 𝓝[s] z, fderivWithin ℝ ψ s w τ = X (ψ w) := by
    filter_upwards [hv,hsrc,hU,self_mem_nhdsWithin] with w h₁ h₂ h₃ h₄
    rw [chart_derivative hs hΨ (Ψ z) h₄ h₂,h₁]
    exact (B.eval h₂ h₃.2).symm
  obtain ⟨F,hF,he⟩ := flow_pairing A.metric hs hz hc hcψ A.mem hX hv' a b
  have hE : (fun w => g (Ψ w) (mfderivWithin D I Ψ s w a) (mfderivWithin D I Ψ s w b))
      =ᶠ[𝓝[s] z] fun w => hg.representative (Ψ z) (ψ w) (fderivWithin ℝ ψ s w a)
        (fderivWithin ℝ ψ s w b) := by
    filter_upwards [hsrc,hU,self_mem_nhdsWithin] with w h₂ h₃ h₄
    rw [chart_derivative hs hΨ (Ψ z) h₄ h₂,chart_derivative hs hΨ (Ψ z) h₄ h₂]
    exact (A.eval h₂ h₃.1 _ _).symm
  refine ⟨F,hF.congr_of_eventuallyEq hE (hE.self_of_nhdsWithin hz),he.trans ?_⟩
  have hd (v : Q) : fderiv ℝ X (ψ z) (fderivWithin ℝ ψ s z v) + christoffel
      (hg.representative (Ψ z)) (ψ z) (fderivWithin ℝ ψ s z v) (X (ψ z)) =
      chartD I (Ψ z) (Ψ z) (hg.vectorDerivative Y (Ψ z) (mfderivWithin D I Ψ s z v)) := by
    rw [SmoothMetric.vectorDerivative,B.vectorDerivativeInChart_apply A.source,
      (chartD_invertible I A.source).self_apply_inverse,chart_derivative hs hΨ (Ψ z) hz A.source]
    rfl
  rw [hd,hd,chart_derivative hs hΨ (Ψ z) hz A.source,chart_derivative hs hΨ (Ψ z) hz A.source]
  exact congrArg₂ (· + ·) (A.eval A.source A.mem _ _) (A.eval A.source A.mem _ _)

end Manifold

end Coarea
end Curvature
