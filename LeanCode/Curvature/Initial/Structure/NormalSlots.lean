import Curvature.Initial.Structure.NormalSlots.Action

/-!
# Normal slots of the differentiated second form

Lemma 49.9 (`st:initial-angular:structure`), normal-slot identities
of part (c). The product rule accounts for the variation of the
normal field inside a vanishing slot. The second test vector is
arbitrary and can itself be the normal.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)

theorem normalTheta_symm (hp : p ∈ U) (v w : TangentSpace I p) :
    D.normalTheta p v w = D.normalTheta p w v := by
  obtain ⟨X,hX,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have he : (fun q => D.theta q (X q) (Y q)) =ᶠ[𝓝 p] fun q => D.theta q (Y q) (X q) :=
    (D.open_set.eventually_mem hp).mono fun _ hq => D.theta_symm hq _ _
  have ha : act (normal g u) (fun q => D.theta q (X q) (Y q)) p =
      act (normal g u) (fun q => D.theta q (Y q) (X q)) p :=
    DFunLike.congr_fun (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (normal g u p)
  rw [D.normalTheta_action ho inter_subset_left hm (hX.mono inter_subset_right)
    (hY.mono inter_subset_right),D.normalTheta_action ho inter_subset_left hm
      (hY.mono inter_subset_right) (hX.mono inter_subset_right),ha,
      D.theta_symm hp _ (Y p),D.theta_symm hp (X p)]
  ring

theorem normalTheta_normal_left (hp : p ∈ U) (v : TangentSpace I p) :
    D.normalTheta p (normal g u p) v = -D.theta p (D.alpha p) v := by
  obtain ⟨Y,hY,rfl⟩ := prescribed p v
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have he : (fun q => D.theta q (normal g u q) (Y q)) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    (D.open_set.eventually_mem hp).mono fun _ hq => D.theta_normal_left hq _
  have ha : act (normal g u) (fun q => D.theta q (normal g u q) (Y q)) p = 0 := by
    unfold act mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  rw [D.normalTheta_action ho inter_subset_left hm (D.smooth_normal.mono inter_subset_left)
    (hY.mono inter_subset_right),ha,D.theta_normal_left hp,sub_zero,zero_sub]
  rfl

theorem normalTheta_normal_right (hp : p ∈ U) (v : TangentSpace I p) :
    D.normalTheta p v (normal g u p) = -D.theta p (D.alpha p) v := by
  rw [D.normalTheta_symm hp,D.normalTheta_normal_left hp]

theorem normalTheta_normal_normal (hp : p ∈ U) :
    D.normalTheta p (normal g u p) (normal g u p) = 0 := by
  rw [D.normalTheta_normal_left hp,D.theta_normal_right hp,neg_zero]

end Curvature.Initial.LocalLevels.Data
