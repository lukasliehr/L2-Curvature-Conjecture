import Curvature.Geometry.TimeCut.Basic

/-!
# Induced Lorentz metric and preservation of the clock normal

For `st:finite-P1:cauchy-restriction`, a full rank inclusion is an
isometry for its induced metric. On the ambient side the clock need
only be C¹. Its gradient, lapse, normal and velocity pull back even
at newly introduced boundary points.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K : Time.Domain}
    (C : Structure I t K)

local notation "R" => (𝓡∂ 4)

def metric (g : BilinearField I M) : letI := C.charts
    BilinearField R (Cut t K) :=
  letI := C.charts
  inducedField R I Subtype.val g

theorem metric_apply (g : BilinearField I M) (p : Cut t K) :
    letI := C.charts
    ∀ u v : TangentSpace R p,
      C.metric g p u v = g p.val (mfderiv R I Subtype.val p u) (mfderiv R I Subtype.val p v) :=
  fun _ _ => rfl

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] {g : BilinearField I M}
    (hg : IsLorentzian I g) (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t)

include hg

theorem metric_smooth : letI := C.charts
    SmoothMetric R (C.metric g) := by
  letI := C.charts
  letI := C.manifold
  apply smooth_inducedField hg.toSmoothMetric (C.smooth.mdifferentiable (by simp)) C.extensions
  intro p v w he
  apply (C.invertible p).injective
  apply hg.nondegenerate
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (C.invertible p).surjective z
  exact DFunLike.congr_fun he u

theorem lorentzian : letI := C.charts
    IsLorentzian R (C.metric g) := by
  letI := C.charts
  letI := C.manifold
  refine ⟨C.metric_smooth hg,by simp,fun p => ?_⟩
  obtain ⟨L,hL⟩ := C.invertible p
  have hd : finrank ℝ E = finrank ℝ Model := by
    rw [← tangent_finrank (I := I) p.val,← tangent_finrank (I := R) p]
    exact L.toLinearEquiv.finrank_eq.symm
  obtain ⟨b,hb⟩ := hg.frame p.val
  let e := finCongr hd
  refine ⟨(b.map L.symm.toLinearEquiv).reindex e,fun i j => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,C.metric_apply,← hL,Basis.reindex_apply,
    Basis.reindex_apply,Basis.map_apply,Basis.map_apply]
  change g p.val (L (L.symm (b (e.symm i)))) (L (L.symm (b (e.symm j)))) = _
  rw [L.apply_symm_apply,L.apply_symm_apply,← ContinuousLinearMap.toBilinForm_apply,hb]
  have h0 : e ⟨0, by have := hg.dim; omega⟩ = ⟨0,by simp [Model]⟩ := rfl
  simp [Equiv.symm_apply_eq,h0]

include ht

theorem gradient (p : Cut t K) : letI := C.charts
    mfderiv R I Subtype.val p (Curvature.gradient R (C.metric g) (t ∘ Subtype.val) p) =
      Curvature.gradient I g t p.val := by
  letI := C.charts
  letI := C.manifold
  apply hg.nondegenerate
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (C.invertible p).surjective w
  rw [← C.metric_apply,(C.metric_smooth hg).gradient_pairing,hg.gradient_pairing]
  exact mfderiv_comp_apply p (ht.mdifferentiable one_ne_zero p.val)
    (C.smooth.mdifferentiable (by simp) p) v

theorem clockSquare (p : Cut t K) : letI := C.charts
    Curvature.clockSquare R (C.metric g) (t ∘ Subtype.val) p = Curvature.clockSquare I g t p.val := by
  letI := C.charts
  rw [Curvature.clockSquare,Curvature.clockSquare,C.metric_apply,C.gradient hg ht]

theorem lapse (p : Cut t K) : letI := C.charts
    Curvature.lapse R (C.metric g) (t ∘ Subtype.val) p = Curvature.lapse I g t p.val := by
  letI := C.charts
  rw [Curvature.lapse,Curvature.lapse,C.clockSquare hg ht]

theorem normal (p : Cut t K) : letI := C.charts
    mfderiv R I Subtype.val p (Curvature.normal R (C.metric g) (t ∘ Subtype.val) p) =
      Curvature.normal I g t p.val := by
  letI := C.charts
  rw [Curvature.normal,Curvature.normal,map_smul,C.lapse hg ht,C.gradient hg ht]

theorem normalVelocity (p : Cut t K) : letI := C.charts
    mfderiv R I Subtype.val p (Curvature.normalVelocity R (C.metric g) (t ∘ Subtype.val) p) =
      Curvature.normalVelocity I g t p.val := by
  letI := C.charts
  rw [Curvature.normalVelocity,Curvature.normalVelocity,map_smul,C.lapse hg ht,C.normal hg ht]

end Curvature.TimeCut.Structure
