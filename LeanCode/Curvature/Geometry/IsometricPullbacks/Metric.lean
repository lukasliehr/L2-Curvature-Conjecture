import Curvature.Geometry.IsometricPullbacks.Charts
import Curvature.Geometry.BorelNorm.Jets

/-!
# Transport of metric slots and curvature

For `st:fm208-1:isometric-pullbacks`, every index operation can be
computed in a basis and its image. The curvature identities also
hold on all derivative slots, as a consequence of the full ambient
transport theorem on the two boundaryless manifolds.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M N ∞) {r s : ℕ}
local notation "I" => 𝓘(ℝ,E)
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]
    {g : BilinearField 𝓘(ℝ,E) M} {h : BilinearField 𝓘(ℝ,E) N}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hh : IsRiemannian 𝓘(ℝ,E) h)
    (he : inducedField 𝓘(ℝ,E) 𝓘(ℝ,E) e h = g)

include he

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem symm : inducedField I I e.symm g = h := by
  funext p
  have he' : e ∘ e.symm = id := funext e.apply_symm_apply
  have hd := mfderiv_comp p (e.mdifferentiable (by simp) (e.symm p))
    (e.symm.mdifferentiable (by simp) p)
  rw [he',mfderiv_id] at hd
  have hD (u : TangentSpace I p) :
      mfderiv I I e (e.symm p) (mfderiv I I e.symm p u) = u :=
    DFunLike.congr_fun hd.symm u
  ext u v
  rw [inducedField_apply,metric_apply e he,hD,hD]
  exact congrArg (fun q => h q u v) (e.apply_symm_apply p)

theorem form : Tensor.ofFormField g = pull e (Tensor.ofFormField h) := by
  funext p
  letI := tangent_finite I p
  letI := tangent_finite I (e p)
  let b := finBasis ℝ (TangentSpace I p)
  apply (Tensor.components b 0 2).injective
  funext ij
  rw [Tensor.components_eq_evaluate,Tensor.components_eq_evaluate,evaluate,Tensor.ofFormField,Tensor.ofFormField,Tensor.ofBilinear_apply,
    Tensor.ofBilinear_apply]
  exact metric_apply e he _ _ _

theorem lowerSlot (i : Fin (r+1)) (j : Fin (s+1)) (A : Tensor.Field E N (r+1) s) :
    hg.lowerSlot i j (pull e A) = pull e (hh.lowerSlot i j A) := by
  funext p
  letI := tangent_finite I p
  let b := finBasis ℝ (TangentSpace I p)
  let c := b.map (tangent e p)
  apply (Tensor.components b r (s+1)).injective
  funext ij
  obtain ⟨u,v⟩ := ij
  obtain ⟨⟨k,w⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ => Fin (finrank ℝ (TangentSpace I p))) j).surjective v
  rw [components]
  change Tensor.components b _ _ (Tensor.lower (hg.flat p) i j (pull e A p))
      (u,j.insertNth k w) =
    Tensor.components c _ _ (Tensor.lower (hh.flat (e p)) i j (A (e p))) (u,j.insertNth k w)
  rw [Tensor.lower_components b _ (hg.symm p),Tensor.lower_components c _ (hh.symm (e p)),
    components]
  exact Finset.sum_congr rfl fun a _ => congrArg (· * _) (metric_apply e he p (b k) (b a))

theorem raiseSlot (i : Fin (r+1)) (j : Fin (s+1)) (A : Tensor.Field E N r (s+1)) :
    (hg.lowerSlot i j).symm (pull e A) = pull e ((hh.lowerSlot i j).symm A) := by
  apply (hg.lowerSlot i j).injective
  rw [LinearEquiv.apply_symm_apply,lowerSlot e hg hh he,LinearEquiv.apply_symm_apply]

theorem metricPair (A B : Tensor.Field E N r s) (p : M) :
    Tensor.metricPair (hg.flat p) r s (pull e A p) (pull e B p) =
      Tensor.metricPair (hh.flat (e p)) r s (A (e p)) (B (e p)) := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  let c := b.map (tangent e p)
  have hb' (i j) : hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb i j
  have hc (i j) : hh.flat (e p) (c i) (c j) = if i = j then 1 else 0 :=
    (metric_apply e he p (b i) (b j)).symm.trans (hb' i j)
  rw [Tensor.metricPair_ortho hb',Tensor.metricPair_ortho hc,components,components]

theorem tensorNorm (A : Tensor.Field E N r s) (p : M) :
    hg.tensorNorm (pull e A p) = hh.tensorNorm (A (e p)) := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  let c := b.map (tangent e p)
  have hb' (i j) : hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb i j
  have hc (i j) : hh.flat (e p) (c i) (c j) = if i = j then 1 else 0 :=
    (metric_apply e he p (b i) (b j)).symm.trans (hb' i j)
  rw [IsRiemannian.tensorNorm,IsRiemannian.tensorNorm,Tensor.metricNorm_ortho hb',
    Tensor.metricNorm_ortho hc,components]

theorem curvature (j : ℕ) : hg.jetTensor j = pull e (hh.jetTensor j) := by
  funext p
  letI := tangent_finite I p
  letI := tangent_finite I (e p)
  let b := finBasis ℝ (TangentSpace I p)
  apply (Tensor.components b _ _).injective
  funext ij
  rw [Tensor.components_eq_evaluate,Tensor.components_eq_evaluate,evaluate,SmoothMetric.jetTensor,SmoothMetric.jetTensor,
    ← Tensor.covariant_apply,← Tensor.covariant_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact hg.jet_map hh.toSmoothMetric (e.contMDiff.mdifferentiable (by simp))
    (chartExtensions_of_smooth e.contMDiff) rfl (metric_apply e he) j p _

theorem ricciJetTensor (j : ℕ) : hg.ricciJetTensor j = pull e (hh.ricciJetTensor j) := by
  funext p
  letI := tangent_finite I p
  letI := tangent_finite I (e p)
  let b := finBasis ℝ (TangentSpace I p)
  apply (Tensor.components b _ _).injective
  funext ij
  rw [Tensor.components_eq_evaluate,Tensor.components_eq_evaluate,evaluate,SmoothMetric.ricciJetTensor,SmoothMetric.ricciJetTensor,
    ← Tensor.covariant_apply,← Tensor.covariant_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact hg.ricciJet_map hh.toSmoothMetric (e.contMDiff.mdifferentiable (by simp))
    (chartExtensions_of_smooth e.contMDiff) rfl (metric_apply e he) j p _

end Curvature.IsometricPullback
