import Curvature.Initial.Structure.Sources.Basic
import Curvature.Geometry.IsometricPullbacks.Regularity

/-!
# Symmetric combined source and the tangential one-form

The exchange of the two arguments in the normal derivative of k is
justified on the open set where k is smooth and symmetric. Ricci is
already in the required slot order for the formula for H.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)


variable (k : BilinearField 𝓘(ℝ,V) M)

variable {p : M} {W : Set M} {X Y : TangentField V M}

theorem sourceTensor_smooth (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U) :
    Tensor.RegularOn (finBasis ℝ V) ∞ (D.sourceTensor k) U := by
  have hr := D.metric.toSmoothMetric.regular_ricciJetTensor
    (chartExtensions_of_smooth contMDiff_id) (finBasis ℝ V) 0
  exact (Tensor.smooth_covAlong D.metric.toSmoothMetric D.open_set D.smooth_normal hk).add
    (Optical.regular_mono (IsometricPullback.regular_of_coarea _ hr) (subset_univ _))

private theorem form_value (r : M) (z : Fin 2 → TangentSpace I r) :
    Optical.value (Tensor.ofFormField k r) z = k r (z 0) (z 1) := by
  letI := tangent_finite I r
  rw [Tensor.ofFormField, Optical.value_bilinear]
  rfl

theorem normalK_action (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hY : SmoothOn Y W) :
    D.normalK k p (X p) (Y p) =
      normalAction g u (fun r => k r (X r) (Y r)) p -
        k p (D.metric.toSmoothMetric.cov (normal g u) X p) (Y p) -
        k p (X p) (D.metric.toSmoothMetric.cov (normal g u) Y p) := by
  letI := tangent_finite I p
  let B : Fin 2 → TangentField V M := ![X,Y]
  have hb : ∀ i, SmoothOn (B i) W := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  have he : ![X p,Y p] = fun i => B i p := by
    funext i
    fin_cases i <;> rfl
  rw [normalK, normalKTensor, Optical.bilinear_apply, he,
    Optical.covAlong_value D.metric.toSmoothMetric ho hp (Optical.regular_mono hk hw)
      (normal g u) hb, Fin.sum_univ_two, ← sub_sub]
  simp only [form_value, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

theorem normalK_symm (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hs : ∀ r ∈ U, ∀ v w, k r v w = k r w v) (hp : p ∈ U) (v w : TangentSpace I p) :
    D.normalK k p v w = D.normalK k p w v := by
  obtain ⟨X,hX,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have he : (fun r => k r (X r) (Y r)) =ᶠ[𝓝 p] fun r => k r (Y r) (X r) :=
    (D.open_set.eventually_mem hp).mono fun _ hr => hs _ hr _ _
  have ha : normalAction g u (fun r => k r (X r) (Y r)) p =
      normalAction g u (fun r => k r (Y r) (X r)) p :=
    DFunLike.congr_fun (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (normal g u p)
  rw [D.normalK_action k hk ho inter_subset_left hm (hX.mono inter_subset_right)
    (hY.mono inter_subset_right), D.normalK_action k hk ho inter_subset_left hm
      (hY.mono inter_subset_right) (hX.mono inter_subset_right), ha,
      hs _ hp _ (Y p), hs _ hp (X p)]
  ring

theorem combined_symm (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hs : ∀ r ∈ U, ∀ v w, k r v w = k r w v) (hp : p ∈ U) (v w : TangentSpace I p) :
    D.combined k p v w = D.combined k p w v := by
  rw [D.combined_apply, D.combined_apply, D.normalK_symm k hk hs hp v w, D.metric.ricciValue_symm]

theorem H_apply (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hs : ∀ r ∈ U, ∀ v w, k r v w = k r w v) (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    ∀ v, D.H k s x v =
      -D.normalK k x.val (normal g u x.val) (D.incl s x v) -
        D.metric.ricciValue x.val (D.incl s x v) (normal g u x.val) := by
  letI := (D.embedded s).charted
  intro v
  rw [H, LinearMap.neg_apply, D.eta_apply, D.combined_apply,
    D.normalK_symm k hk hs x.property.1]
  ring

end Data
end Curvature.Initial.LocalLevels
