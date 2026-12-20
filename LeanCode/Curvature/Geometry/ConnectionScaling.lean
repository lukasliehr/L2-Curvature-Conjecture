import Curvature.Geometry.Connection
import Curvature.Geometry.Bianchi
import Curvature.Geometry.RicciFrames

/-!
# Constant metric rescaling, including the boundary

Part 2, `st:fd008-1:connection`. The two metric representatives may have
unrelated extensions off the allowed side. Equality of the connection
coefficients on that side is enough to identify their first ambient
derivatives and thus both curvature operators, even at a face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → Form E} {U : Set E} {c : ℝ}

theorem Chart.IsMetricOn.scale (h : IsMetricOn G U) (hc : 0 < c) : IsMetricOn (c • G) U := by
  refine ⟨h.isOpen,h.smooth.const_smul c,fun x hx u v => ?_,fun x hx => ?_⟩
  · exact congrArg (c * ·) (h.symm x hx u v)
  apply Form.invertible_of_injective
  intro u v huv
  exact (h.invertible _ hx).injective (smul_right_injective _ hc.ne' huv)

theorem Chart.IsMetricOn.christoffel_scale (h : IsMetricOn G U) (hc : 0 < c) :
    EqOn (christoffel (c • G)) (christoffel G) U := by
  intro x hx
  symm
  apply (h.scale hc).christoffel_unique hx _ (h.christoffel_symm hx)
  intro u v w
  have hd := (h.smooth.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he : fderiv ℝ (c • G) x = c • fderiv ℝ G x := fderiv_const_smul hd c
  rw [he]
  change c * fderiv ℝ G x u v w = c * G x (christoffel G x u v) w +
    c * G x v (christoffel G x u w)
  rw [h.compatible hx,mul_add]

end Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
    {g h : BilinearField I M} {c : ℝ}

theorem SmoothMetric.scale (hg : SmoothMetric I g) (hc : 0 < c) :
    SmoothMetric I (c • g) := by
  refine ⟨fun p u v => congrArg (c * ·) (hg.symm p u v),?_,?_⟩
  · intro p u v huv
    exact hg.nondegenerate p (smul_right_injective _ hc.ne' huv)
  · intro p a ha i j
    obtain ⟨U,f,ho,hp,hf,he⟩ := hg.entries p a ha i j
    refine ⟨U,c • f,ho,hp,hf.const_smul c,fun y hy => ?_⟩
    exact congrArg (c * ·) (he hy)

/-- Equality of Christoffel coefficients at every point, tested using
arbitrary open metric representatives in each of the original charts. -/
def SameConnection (I : ModelWithCorners ℝ E H) (g h : BilinearField I M) : Prop :=
  ∀ ⦃a p : M⦄ ⦃G G' : E → Form E⦄ ⦃U V : Set E⦄,
    MetricRepresentative I g a p G U → MetricRepresentative I h a p G' V →
    christoffel G (extChartAt I a p) = christoffel G' (extChartAt I a p)

variable {a p : M} {G G' : E → Form E} {U V : Set E}

theorem MetricRepresentative.scale (A : MetricRepresentative I g a p G U) (hc : 0 < c) :
    MetricRepresentative I (c • g) a p (c • G) U := by
  refine ⟨A.source,A.mem,A.metric.scale hc,fun y hy => ?_⟩
  ext u v
  exact congrArg (fun B : Form E => c * B u v) (A.agrees hy)

theorem sameConnection_scale (g : BilinearField I M) (hc : 0 < c) :
    SameConnection I g (c • g) := by
  intro a p G G' U V A B
  have h := A.scale hc
  let S := (extChartAt I a).target ∩ (U ∩ V)
  have he : EqOn (c • G) G' S := fun _ hy =>
    (h.agrees ⟨hy.1,hy.2.1⟩).trans (B.agrees ⟨hy.1,hy.2.2⟩).symm
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_extChartAt_target a).inter
    (A.metric.isOpen.inter B.metric.isOpen)
  exact (A.metric.christoffel_scale hc A.mem).symm.trans
    (h.metric.christoffel_eqOn B.metric hu (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
      he ⟨(extChartAt I a).map_source A.source,A.mem,B.mem⟩)

namespace SameConnection

theorem on_overlap (hΓ : SameConnection I g h) (A : MetricRepresentative I g a p G U)
    (B : MetricRepresentative I h a p G' V) :
    EqOn (christoffel G) (christoffel G') ((extChartAt I a).target ∩ (U ∩ V)) := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hx.1
  exact hΓ (show MetricRepresentative I g a q G U from ⟨hq,hx.2.1,A.metric,A.agrees⟩)
    (show MetricRepresentative I h a q G' V from ⟨hq,hx.2.2,B.metric,B.agrees⟩)

theorem curvature_on_overlap (hΓ : SameConnection I g h)
    (A : MetricRepresentative I g a p G U) (B : MetricRepresentative I h a p G' V) :
    EqOn (curvatureOp (christoffel G)) (curvatureOp (christoffel G'))
      ((extChartAt I a).target ∩ (U ∩ V)) := by
  letI := FiniteDimensional.complete ℝ E
  have he := hΓ.on_overlap A B
  have hd := fderiv_eqOn ((uniqueDiffOn_extChartAt_target a).inter
    (A.metric.isOpen.inter B.metric.isOpen)) A.metric.isOpen B.metric.isOpen
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2) A.metric.smooth_christoffel
    B.metric.smooth_christoffel he
  intro y hy
  rw [curvatureOp,curvatureOp,he hy,hd hy]

variable [IsManifold I 1 M] (hΓ : SameConnection I g h) (hg : SmoothMetric I g)
    (hh : SmoothMetric I h)
include hΓ

theorem vectorDerivative_eq : hg.vectorDerivative = hh.vectorDerivative := by
  funext X p
  obtain ⟨_,A⟩ := hg.representative_spec p
  obtain ⟨_,B⟩ := hh.representative_spec p
  rw [SmoothMetric.vectorDerivative,SmoothMetric.vectorDerivative,
    vectorDerivativeInChart,vectorDerivativeInChart,hΓ A B]

theorem curvature_eq (p : M) :
    curvatureOp (christoffel (hg.representative p)) (extChartAt I p p) =
      curvatureOp (christoffel (hh.representative p)) (extChartAt I p p) := by
  obtain ⟨_,A⟩ := hg.representative_spec p
  obtain ⟨_,B⟩ := hh.representative_spec p
  exact hΓ.curvature_on_overlap A B ⟨mem_extChartAt_target p,A.mem,B.mem⟩

theorem mixed_eq : hg.mixed = hh.mixed := by
  funext p u v w
  rw [SmoothMetric.mixed,SmoothMetric.mixed,hΓ.curvature_eq hg hh p]

theorem ricci_eq : hg.ricciJet 0 = hh.ricciJet 0 := by
  funext p
  unfold SmoothMetric.ricciJet ricciJetInChart
  simp only [covJet_zero,Function.comp_apply,ricci,ricciEnd,hΓ.curvature_eq hg hh p]

end SameConnection

variable [IsManifold I 1 M]

theorem SmoothMetric.connection_scaling (hg : SmoothMetric I g) (hc : 0 < c) :
    let hh := hg.scale hc
    SameConnection I (c • g) g ∧
    hh.vectorDerivative = hg.vectorDerivative ∧ hh.mixed = hg.mixed ∧
    hh.jet 0 = c • hg.jet 0 ∧ hh.ricciJet 0 = hg.ricciJet 0 := by
  let hh := hg.scale hc
  have hΓ := sameConnection_scale g hc
  refine ⟨fun _ _ _ _ _ _ A B => (hΓ B A).symm,
    (hΓ.vectorDerivative_eq hg hh).symm,(hΓ.mixed_eq hg hh).symm,?_,
    (hΓ.ricci_eq hg hh).symm⟩
  funext p
  ext v
  change hh.four p (v 0) (v 1) (v 2) (v 3) = c * hg.four p (v 0) (v 1) (v 2) (v 3)
  rw [hh.lower_mixed,hg.lower_mixed,hΓ.mixed_eq hg hh]
  rfl

end Curvature
