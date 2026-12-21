import Curvature.Geometry.DifferentialBianchi.Contractions
import Curvature.Geometry.Clock

/-!
# Differential Bianchi identities in the ambient tangent space

For `sc:geometry:bianchi` all four statements are pointwise, so they
apply to the values of any smooth vector fields on an open set. The
contractions accept any basis. For a face the derivatives still use
the entire ambient fibre, and the differential of scalar curvature
is the manifold differential of the original scalar field.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.SmoothMetric
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {p : M}

/-- The mixed derivative as a linear endomorphism. Lowering its output
recovers the first covariant jet of the four-slot curvature tensor. -/
def mixedDerivative (p : M) (u v w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  let L := chartD I p p
  let B := curvatureOpDerivative (hg.representative p) (extChartAt I p p) (L u) (L v) (L w)
  (L.inverse.comp (B.comp L)).toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem jetInChart_one {a : M} (G : E → Form E) (u v w z t : TangentSpace I p) :
    jetInChart I a G 1 p ![u,v,w,z,t] = curvatureD G (extChartAt I a p)
      (chartD I a p u) (chartD I a p v) (chartD I a p w) (chartD I a p z) (chartD I a p t) := by
  let L := chartD I a p
  have he : (fun i : Fin 5 => L (![u,v,w,z,t] i)) = ![L u,L v,L w,L z,L t] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (curvatureJet G 1 (extChartAt I a p)) he

theorem jet_one (u v w z t : TangentSpace I p) :
    hg.jet 1 p ![u,v,w,z,t] = curvatureD (hg.representative p) (extChartAt I p p)
      (chartD I p p u) (chartD I p p v) (chartD I p p w) (chartD I p p z) (chartD I p p t) :=
  jetInChart_one (a := p) (hg.representative p) _ _ _ _ _

theorem ricciJet_one (u v w : TangentSpace I p) :
    hg.ricciJet 1 p ![u,v,w] = formD (hg.representative p) (ricci (hg.representative p))
      (extChartAt I p p) (chartD I p p u) (chartD I p p v) (chartD I p p w) := by
  let L := chartD I p p
  have he : (fun i : Fin 3 => L (![u,v,w] i)) = ![L u,L v,L w] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (covDeriv (christoffel (hg.representative p))
    (covTwo (E := E) ∘ ricci (hg.representative p)) (extChartAt I p p)) he

theorem lower_mixedDerivative (u v w z t : TangentSpace I p) :
    hg.jet 1 p ![u,v,w,z,t] = g p (hg.mixedDerivative p u v w t) z := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨_,hP⟩ := hg.representative_spec p
  rw [hg.jet_one,← hP.eval hP.source hP.mem]
  let L := chartD I p p
  change _ = hg.representative p (extChartAt I p p)
    (L (L.inverse (curvatureOpDerivative (hg.representative p) (extChartAt I p p) (L u) (L v) (L w) (L t)))) (L z)
  rw [(chartD_invertible I hP.source).self_apply_inverse]
  exact hP.metric.lower_curvatureD hP.mem (L u) (L v) (L w) (L z) (L t)

theorem second_bianchi (u v w z t : TangentSpace I p) :
    hg.jet 1 p ![u,v,w,z,t] + hg.jet 1 p ![v,w,u,z,t] + hg.jet 1 p ![w,u,v,z,t] = 0 := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨_,hP⟩ := hg.representative_spec p
  let L := chartD I p p
  rw [hg.jet_one,hg.jet_one,hg.jet_one]
  exact hP.metric.second_bianchi hP.mem (L u) (L v) (L w) (L z) (L t)

theorem second_bianchi_endomorphism (u v w : TangentSpace I p) :
    hg.mixedDerivative p u v w + hg.mixedDerivative p v w u + hg.mixedDerivative p w u v = 0 := by
  ext t
  apply hg.nondegenerate p
  ext z
  have he := hg.second_bianchi u v w z t
  simp only [hg.lower_mixedDerivative] at he
  simp only [LinearMap.add_apply,LinearMap.zero_apply,map_add,add_apply,map_zero,zero_apply]
  exact he

theorem mixedDerivative_eq (ha : HasChartExtensions I I (id : M → M))
    {a : M} {G : E → Form E} {U : Set E} (hG : MetricRepresentative I g a p G U)
    (u v w t : TangentSpace I p) :
    chartD I a p (hg.mixedDerivative p u v w t) =
      curvatureOpDerivative G (extChartAt I a p)
        (chartD I a p u) (chartD I a p v) (chartD I a p w) (chartD I a p t) := by
  letI := FiniteDimensional.complete ℝ E
  apply (hG.metric.invertible _ hG.mem).injective
  ext z
  obtain ⟨z,rfl⟩ := (chartD_invertible I hG.source).surjective z
  rw [hG.eval hG.source hG.mem,← hg.lower_mixedDerivative,hg.jet_eq ha hG,
    ← hG.metric.lower_curvatureD hG.mem]
  exact jetInChart_one _ _ _ _ _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contracted_curvature (b : Basis ι ℝ (TangentSpace I p))
    (v w z : TangentSpace I p) :
    let Q := Matrix.of fun i j => g p (b i) (b j)
    (∑ i, ∑ j, Q⁻¹ i j * hg.jet 1 p ![b i,b j,v,w,z]) =
      hg.ricciJet 1 p ![w,v,z] - hg.ricciJet 1 p ![z,v,w] := by
  intro Q
  obtain ⟨_,hP⟩ := hg.representative_spec p
  obtain ⟨e,he⟩ := chartD_invertible I hP.source
  let c := b.map e.toLinearEquiv
  have hc (i) : c i = chartD I p p (b i) := DFunLike.congr_fun he (b i)
  have heq : Q = gram (hg.representative p (extChartAt I p p)) c := by
    ext i j
    rw [gram_apply,hc,hc,hP.eval hP.source hP.mem]
    rfl
  rw [heq]
  let L := chartD I p p
  have ht := hP.metric.contracted_curvature hP.mem c (L v) (L w) (L z)
  simp_rw [hc] at ht
  simp only [hg.jet_one,hg.ricciJet_one]
  exact ht

theorem scalar_deriv (ha : HasChartExtensions I I (id : M → M)) (p : M) :
    mvfderiv I hg.scalar p =
      (fderiv ℝ (scalarCurvature (hg.representative p)) (extChartAt I p p)).comp (chartD I p p) := by
  obtain ⟨U,hP⟩ := hg.representative_spec p
  have h : ScalarRepresentative I hg.scalar p p (scalarCurvature (hg.representative p)) U :=
    ⟨hP.metric.isOpen,hP.mem,hP.metric.smooth_scalarCurvature,fun z hz hu =>
      (hg.scalar_eq ha (show MetricRepresentative I g p z (hg.representative p) U from
        ⟨hz,hu,hP.metric,hP.agrees⟩)).symm⟩
  exact h.deriv hP.source hP.mem

theorem contracted_bianchi (ha : HasChartExtensions I I (id : M → M))
    (b : Basis ι ℝ (TangentSpace I p)) (v : TangentSpace I p) :
    let Q := Matrix.of fun i j => g p (b i) (b j)
    (∑ i, ∑ j, Q⁻¹ i j * hg.ricciJet 1 p ![b i,b j,v]) =
      1/2 * mvfderiv I hg.scalar p v := by
  intro Q
  obtain ⟨_,hP⟩ := hg.representative_spec p
  obtain ⟨e,he⟩ := chartD_invertible I hP.source
  let c := b.map e.toLinearEquiv
  have hc (i) : c i = chartD I p p (b i) := DFunLike.congr_fun he (b i)
  have heq : Q = gram (hg.representative p (extChartAt I p p)) c := by
    ext i j
    rw [gram_apply,hc,hc,hP.eval hP.source hP.mem]
    rfl
  rw [heq,hg.scalar_deriv ha p]
  have ht := hP.metric.contracted_bianchi hP.mem c (chartD I p p v)
  simp_rw [hc] at ht
  simp only [hg.ricciJet_one,ContinuousLinearMap.comp_apply]
  exact ht

end Curvature.SmoothMetric
