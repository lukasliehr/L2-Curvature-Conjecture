import Curvature.Connection.Connection.Forms

/-!
# Smoothness of the frame components on both sides of the calculation

For Definitions 37.1–2 (`st:connection:setting`, `st:connection:connection`).
Extend the metric and the three input fields on a common neighbourhood,
then evaluate the open curvature operator on their representatives.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem mixed_smooth (hg : SmoothMetric I g)
    (hatlas : HasChartExtensions I I (id : M → M))
    {X Y Z : ∀ p : M, TangentSpace I p}
    (hX : SmoothField I X) (hY : SmoothField I Y) (hZ : SmoothField I Z) :
    SmoothField I (fun p => hg.mixed p (X p) (Y p) (Z p)) := by
  letI := FiniteDimensional.complete ℝ E
  intro p a hp
  obtain ⟨G,U,A⟩ := hg.local_extension p a hp
  obtain ⟨u,V,B⟩ := hX p a hp
  obtain ⟨v,W,D⟩ := hY p a hp
  obtain ⟨w,L,F⟩ := hZ p a hp
  let S := U ∩ (V ∩ (W ∩ L))
  have hs : IsOpen S := A.metric.isOpen.inter (B.isOpen.inter (D.isOpen.inter F.isOpen))
  have hr := contDiffOn_curvatureOp A.metric.isOpen A.metric.smooth_christoffel
  refine ⟨fun y => curvatureOp (christoffel G) y (u y) (v y) (w y),
    S, hs, ⟨A.mem,B.mem,D.mem,F.mem⟩,
    (((hr.mono inter_subset_left).clm_apply (B.smooth.mono fun _ hy => hy.2.1)).clm_apply
      (D.smooth.mono fun _ hy => hy.2.2.1)).clm_apply (F.smooth.mono fun _ hy => hy.2.2.2), ?_⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hy.1
  have P : MetricRepresentative I g a q G U := ⟨hq,hy.2.1,A.metric,A.agrees⟩
  dsimp only
  rw [vectorEntry_apply hq, hg.mixed_eq hatlas P,
    B.eval hq hy.2.2.1, D.eval hq hy.2.2.2.1, F.eval hq hy.2.2.2.2]

namespace Setting

theorem smooth_Fform {X Y : ∀ p : M, TangentSpace I p}
    (hX : SmoothField I X) (hY : SmoothField I Y) (i j : Fin 4) :
    SmoothScalar I (fun p => C.Fform p (X p) (Y p) i j) := by
  simp_rw [C.Fform_entry, C.metric.lower_mixed]
  exact (SmoothScalar.constant _).mul (C.metric.smooth_pair
    (mixed_smooth C.metric.toSmoothMetric C.atlas hX hY (C.smooth j)) (C.smooth i))

theorem smooth_F (μ ν i j : Fin 4) : SmoothScalar I (fun p => C.F μ ν p i j) :=
  C.smooth_Fform (C.smooth μ) (C.smooth ν) i j

theorem smooth_electric (i j : Fin 3) : SmoothScalar I (C.electric i j) :=
  C.metric.smooth_pair (C.smooth _) (mixed_smooth C.metric.toSmoothMetric C.atlas
    (C.smooth _) (C.smooth _) (C.smooth _))

end Setting
end Curvature.Connection
