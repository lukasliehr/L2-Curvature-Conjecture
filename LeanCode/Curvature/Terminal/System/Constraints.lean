import Curvature.DivCurl.Recovery.Commute.Constraints
import Curvature.Terminal.Setting

/-!
# The hypersurface equations in an arbitrary spatial basis

For `st:terminal-all:system`. The electric identity and the Codazzi
identity are multilinear in their spatial arguments, so equality on an
orthonormal frame gives equality for all arguments. Traces in the frame
become contractions with the full inverse of the Gram matrix.
-/

open Filter Module Set IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal.System

open Harmonic (X)
open DivCurl (TimeOrientation MaximalVacuum Frame)
open Tensor Tensor.WeightedContractions
local notation "I" => 𝓘(ℝ,X)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o) {p : M}
    (c : Basis Spatial ℝ (TangentSpace I p))

omit [IsManifold J ∞ N] in
/-- A product of two linear forms has the same trace in the frame and in
the basis `c`. -/
theorem trace_frame {γ : BilinearField I M} (hγ : IsRiemannian I γ) (e : Frame hγ p)
    (α β : TangentSpace I p →ₗ[ℝ] ℝ) :
    ∑ a, ∑ b, α (c a) * Initial.inverseGram hγ c a b * β (c b) =
      ∑ i, α (e.val i) * β (e.val i) := by
  have hi : Initial.inverseGram hγ c =
      Matrix.of fun i l => ∑ a, c.repr (e.val a) i * c.repr (e.val a) l :=
    (congrArg Inv.inv (by ext i l; rw [LinearMap.BilinForm.toMatrix_apply]; rfl)).trans
      (e.property.inverse_gram c)
  have hs (δ : TangentSpace I p →ₗ[ℝ] ℝ) (i : Spatial) :
      δ (e.val i) = ∑ a, c.repr (e.val i) a * δ (c a) := by
    conv_lhs => rw [← c.sum_repr (e.val i)]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [hi,Matrix.of_apply,hs α,hs β,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- The defect of the electric identity in a frame, as a bilinear form. -/
private def defect (e : Frame h.spatial p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v =>
    h.ambient.four (j p) (mfderiv I J j p u) (T p) (mfderiv I J j p v) (T p) -
      h.spatial.ricciValue p u v + ∑ a, h.k p u (e.val a) * h.k p (e.val a) v)
    (fun u v w => by
      simp only [SmoothMetric.four_eq,SmoothMetric.ricciValue_eq,Chart.curvatureValue,map_add,
        add_apply,add_mul,Finset.sum_add_distrib]
      ring)
    (fun r u w => by
      simp only [SmoothMetric.four_eq,SmoothMetric.ricciValue_eq,Chart.curvatureValue,map_smul,
        smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
      ring)
    (fun u v w => by
      simp only [SmoothMetric.four_eq,SmoothMetric.ricciValue_eq,Chart.curvatureValue,map_add,
        mul_add,Finset.sum_add_distrib]
      ring)
    (fun r u w => by
      simp only [SmoothMetric.four_eq,SmoothMetric.ricciValue_eq,Chart.curvatureValue,map_smul,
        smul_eq_mul,mul_left_comm _ r,← Finset.mul_sum]
      ring)

private theorem defect_zero (e : Frame h.spatial p) : defect h e = 0 := by
  refine e.val.ext fun i => e.val.ext fun l => ?_
  have hc := (h.components e).1
  have he : h.ambient.four (j p) (mfderiv I J j p (e.val i)) (T p)
      (mfderiv I J j p (e.val l)) (T p) = h.ambientArray e i.succ 0 l.succ 0 := by
    rw [MaximalVacuum.ambientArray,h.adapted_zero,h.adapted_succ,h.adapted_succ]
  change h.ambient.four (j p) (mfderiv I J j p (e.val i)) (T p)
      (mfderiv I J j p (e.val l)) (T p) - h.spatial.ricciValue p (e.val i) (e.val l) +
    ∑ a, h.k p (e.val i) (e.val a) * h.k p (e.val a) (e.val l) = 0
  rw [he,hc.symmetry.first,hc.symmetry.second,neg_neg,hc.electric,Matrix.mul_apply]
  simp only [h.kBlock_apply]
  change DivCurl.ricci h.spatial e i l - _ - DivCurl.ricci h.spatial e i l + _ = 0
  ring

/-- The electric curvature for arbitrary spatial arguments. -/
theorem electric_basis (u v : TangentSpace I p) :
    h.ambient.four (j p) (mfderiv I J j p u) (T p) (mfderiv I J j p v) (T p) =
      h.spatial.ricciValue p u v -
        ∑ a, ∑ b, h.k p u (c a) * Initial.inverseGram h.spatial c a b * h.k p (c b) v := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty h.spatial h.spatial_dim p
  have hd : h.ambient.four (j p) (mfderiv I J j p u) (T p) (mfderiv I J j p v) (T p) -
      h.spatial.ricciValue p u v + ∑ a, h.k p u (e.val a) * h.k p (e.val a) v = 0 :=
    DFunLike.congr_fun (DFunLike.congr_fun (defect_zero h e) u) v
  let β : TangentSpace I p →ₗ[ℝ] ℝ :=
    { toFun := fun w => h.k p w v
      map_add' := fun _ _ => by rw [map_add,add_apply]
      map_smul' := fun _ _ => by rw [map_smul,smul_apply]; rfl }
  have ht := trace_frame c h.spatial e (h.k p u).toLinearMap β
  change ∑ a, ∑ b, h.k p u (c a) * Initial.inverseGram h.spatial c a b * h.k p (c b) v =
    ∑ a, h.k p u (e.val a) * h.k p (e.val a) v at ht
  rw [ht]
  linear_combination hd

private theorem last_arguments {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (t : W) (L : V →ₗ[ℝ] W) (v : Fin 3 → V) :
    arguments ({3} : Finset (Fin 4)) t L v = ![L (v 0),L (v 1),L (v 2),t] := by
  let τ : Finset (Fin 4) := {3}
  funext k
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective k
  change Sum.elim (fun _ => t) (L ∘ v) ((slotOrder τ).symm (slotOrder τ i)) = _
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    rw [show slotOrder τ (.inl i) = 3 from Finset.orderEmbOfFin_singleton 3 i]
    rfl
  | inr i =>
    rw [show slotOrder τ (.inr i) = (3 : Fin 4).succAbove i from
      Finset.orderEmbOfFin_compl_singleton_apply (spatial_card τ) i]
    change Fin 3 at i
    fin_cases i <;> rfl

theorem derivative_tensor (p : M) :
    h.dkTensor p = Harmonic.Buffered.nabla h.spatial h.k p :=
  congrFun (covariantDerivative_changeBasis h.spatial.toSmoothMetric
    (h.k_smooth Initial.basis) (finBasis ℝ X)) p

/-- The Codazzi identity in an arbitrary basis. -/
theorem codazzi_basis (a b l : Spatial) :
    components c 0 3 (Harmonic.Buffered.nabla h.spatial h.k p) (Fin.elim0,![a,b,l]) -
      components c 0 3 (Harmonic.Buffered.nabla h.spatial h.k p) (Fin.elim0,![b,a,l]) =
      -h.ambient.four (j p) (mfderiv I J j p (c a)) (mfderiv I J j p (c b))
        (mfderiv I J j p (c l)) (T p) := by
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  have H := DivCurl.Recovery.Commute.codazzi h [] ⟨p,c⟩ a b l
  simp only [List.nil_append,DivCurl.Recovery.Commute.dk_entry,
    DivCurl.Recovery.Commute.jet_nil] at H
  rw [← derivative_tensor]
  refine H.trans (congrArg Neg.neg ?_)
  change components c 0 _ (h.U 0 {3} p) (Fin.elim0,![a,b,l]) = _
  rw [MaximalVacuum.U,temporal_components,h.W_apply]
  refine congrArg (h.ambient.jet 0 (j p)) ?_
  exact last_arguments (T p) (mfderiv I J j p).toLinearMap (c ∘ ![a,b,l])

/-- Vanishing divergence in an arbitrary basis. The derivative slot is first. -/
theorem divergence_basis (l : Spatial) :
    ∑ a, ∑ b, Initial.inverseGram h.spatial c a b *
      components c 0 3 (Harmonic.Buffered.nabla h.spatial h.k p) (Fin.elim0,![b,l,a]) = 0 := by
  have hd := Initial.divergence_components h.spatial h.k c l
  rw [h.initial_divergence p,LinearMap.zero_apply] at hd
  exact hd.symm

end Curvature.Terminal.System
