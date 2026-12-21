import Curvature.Measure.Coarea.ConnectionIdentities.Gradient
import Curvature.Geometry.ClockTransport

/-!
# Smooth fields on the original side of a cap

For st:coarea:null-setting, use open extensions to take scalar products,
sums and positive powers. No differential equation is extended across
either time face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open Chart

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {X Y : ∀ p : M, TangentSpace I p} {u : M → ℝ}

theorem scalar_contMDiff (hu : SmoothScalar I u) : ContMDiff I 𝓘(ℝ,ℝ) ∞ u := by
  intro p
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨f,U,D⟩ := hu p p hp
  have hd := (D.smooth.contDiffAt (D.isOpen.mem_nhds D.mem)).contMDiffAt
  apply (hd.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (D.isOpen.mem_nhds D.mem)] with y hy hU
  exact (D.agrees _ hy hU).symm

theorem smooth_add_field (hX : SmoothField I X) (hY : SmoothField I Y) :
    SmoothField I (X + Y) := by
  intro p a hp
  obtain ⟨A,U,HA⟩ := hX p a hp
  obtain ⟨B,V,HB⟩ := hY p a hp
  refine ⟨A + B, U ∩ V, HA.isOpen.inter HB.isOpen, ⟨HA.mem,HB.mem⟩,
    (HA.smooth.mono inter_subset_left).add (HB.smooth.mono inter_subset_right), ?_⟩
  intro y hy
  rw [Pi.add_apply, HA.agrees (show y ∈ _ from ⟨hy.1,hy.2.1⟩),
    HB.agrees (show y ∈ _ from ⟨hy.1,hy.2.2⟩)]
  simp only [vectorEntry, Pi.add_apply, map_add]

theorem smooth_smul_field (hu : SmoothScalar I u) (hX : SmoothField I X) :
    SmoothField I (u • X) := by
  intro p a hp
  obtain ⟨A,U,HA⟩ := hX p a hp
  obtain ⟨c,V,HC⟩ := hu p a hp
  refine ⟨fun y => c y • A y, U ∩ V, HA.isOpen.inter HC.isOpen, ⟨HA.mem,HC.mem⟩,
    (HC.smooth.mono inter_subset_right).smul (HA.smooth.mono inter_subset_left), ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (extChartAt I a).surjOn hy.1
  dsimp only
  rw [HA.eval hx hy.2.1, HC.agrees x hx hy.2.2, vectorEntry_apply hx, Pi.smul_apply', map_smul]

theorem smooth_neg_scalar (hu : SmoothScalar I u) : SmoothScalar I (-u) := by
  intro p a hp
  obtain ⟨c,V,H⟩ := hu p a hp
  exact ⟨-c, V, H.isOpen, H.mem, H.smooth.neg, fun x hx hv => congrArg Neg.neg (H.agrees x hx hv)⟩

theorem smooth_inv_sqrt (hu : SmoothScalar I u) (hp : ∀ x, 0 < u x) :
    SmoothScalar I (fun x => (Real.sqrt (u x))⁻¹) := by
  intro p a h
  obtain ⟨f,U,H⟩ := hu p a h
  have ho := H.smooth.continuousOn.isOpen_inter_preimage H.isOpen (isOpen_Ioi (a := 0))
  refine ⟨fun y => (Real.sqrt (f y))⁻¹,U ∩ f ⁻¹' Ioi 0,ho,⟨H.mem,?_⟩,?_,?_⟩
  · rw [mem_preimage, H.agrees p h H.mem]
    exact hp p
  · refine ho.contDiffOn_iff.mpr fun y hy => ?_
    have hf : 0 < f y := hy.2
    exact ((H.smooth.contDiffAt (H.isOpen.mem_nhds hy.1)).sqrt hf.ne').inv
      (Real.sqrt_pos.mpr hf).ne'
  · intro x hx hv
    rw [H.agrees x hx hv.1]

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] {g : BilinearField I M}

theorem smooth_metric_scalar (hg : SmoothMetric I g)
    (hX : SmoothField I X) (hY : SmoothField I Y) :
    SmoothScalar I (fun x => g x (X x) (Y x)) := by
  intro p a hp
  obtain ⟨G,W,D⟩ := hg.local_extension p a hp
  obtain ⟨A,U,HA⟩ := hX p a hp
  obtain ⟨B,V,HB⟩ := hY p a hp
  refine ⟨fun z => G z (A z) (B z), W ∩ (U ∩ V), D.metric.isOpen.inter (HA.isOpen.inter HB.isOpen),
    ⟨D.mem,HA.mem,HB.mem⟩,
    ((D.metric.smooth.mono inter_subset_left).clm_apply
      (HA.smooth.mono (fun _ hz => hz.2.1))).clm_apply (HB.smooth.mono (fun _ hz => hz.2.2)), ?_⟩
  intro x hx hu
  rw [HA.eval hx hu.2.1, HB.eval hx hu.2.2, D.eval hx hu.1]

theorem smooth_directional (hg : SmoothMetric I g) (hu : SmoothScalar I u) (hX : SmoothField I X) :
    SmoothScalar I (fun p => mvfderiv I u p (X p)) := by
  have he : (fun p => mvfderiv I u p (X p)) = (fun p => g p (gradient I g u p) (X p)) :=
    funext fun _ => (hg.gradient_pairing _ _ _).symm
  rw [he]
  exact smooth_metric_scalar hg (smooth_gradient hg hu) hX

end Curvature.Coarea
