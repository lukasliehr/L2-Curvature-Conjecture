import Curvature.Initial.Structure.Commutator.Metric

/-!
# Commuting the level transport with leaf gradients

For `st:x3-067:leaf-commutators`, compare the derivative of the
leaf metric pairing with the Lie bracket acting on the scalar.
Test on the projection of an arbitrary local ambient field.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U W : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {Y : TangentField V M} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "Z" => transport g u

theorem gradient_bracket_pair (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hY : SmoothOn Y W) (hy : ∀ q ∈ W, mvfderiv I u q (Y q) = 0) :
    g p (mlieBracket I Z (dP g u f) p) (Y p) =
      act Y (act Z f) p - 2 * D.B p (dP g u f p) (Y p) := by
  have he : (fun q => g q (dP g u f q) (Y q)) =ᶠ[𝓝 p] act Y f := by
    filter_upwards [ho.eventually_mem hp] with q hq
    rw [D.dP_pair (hw hq),D.proj_of_tangent (hy q hq)]
    rfl
  have ha : act Z (fun q => g q (dP g u f q) (Y q)) p = act Z (act Y f) p :=
    DFunLike.congr_fun (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (Z p)
  have hc := Atlas.bracket_action ho hp ((hf.mono hw).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    ((D.smooth_transport.contMDiffAt (D.open_set.mem_nhds (hw hp))).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  change mvfderiv I f p (mlieBracket I Z Y p) = act Z (act Y f) p - act Y (act Z f) p at hc
  rw [D.lie_metric ho hw hp ((D.smooth_dP hf).mono hw) hY (D.proj_tangent (hw hp) _)
    (hy p hp),D.dP_pair (hw hp),D.proj_of_tangent (D.transport_bracket ho hw hp hY hy),
    hc] at ha
  linarith only [ha]

theorem gradient_bracket (hp : p ∈ U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    mlieBracket I Z (dP g u f) p =
      dP g u (act Z f) p - (2:ℝ) • D.raisedB p (dP g u f p) := by
  apply D.metric.nondegenerate p
  ext v
  obtain ⟨Y,hY,rfl⟩ := prescribed p v
  have ht := D.transport_bracket D.open_set Subset.rfl hp (D.smooth_dP hf)
    (fun _ hq => D.proj_tangent hq _)
  have he : g p (mlieBracket I Z (dP g u f) p) (proj g u p (Y p)) =
      g p (mlieBracket I Z (dP g u f) p) (Y p) := by
    rw [proj_apply,map_sub,map_smul,D.metric.symm p _ (normal g u p),
      (D.normal_iff hp _).mpr ht,smul_zero,sub_zero]
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have hr := D.gradient_bracket_pair ho inter_subset_left hm hf
    (D.smooth_proj ho inter_subset_left (hY.mono inter_subset_right))
    (fun _ hq => D.proj_tangent hq.1 _)
  have hb : D.B p (dP g u f p) (proj g u p (Y p)) = D.B p (dP g u f p) (Y p) := by
    rw [D.B_apply,D.B_apply,D.theta_apply,D.theta_apply,D.proj_idem hp]
  rw [he,hb] at hr
  rw [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,D.raisedB_lower,D.dP_pair hp]
  exact hr

end Curvature.Initial.LocalLevels.Data
