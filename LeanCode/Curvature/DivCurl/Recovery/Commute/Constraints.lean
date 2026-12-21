import Curvature.DivCurl.Recovery.Commute.Exchange
import Curvature.DivCurl.Recovery.Regular
import Curvature.DivCurl.Components.Manifold

/-!
# Differentiating the momentum and Codazzi constraints

For `st:a21-intrinsic-recovery:bounds`, first prove tensor equalities
using a spatial orthonormal basis, then differentiate in arbitrary
moving bases. The single normal in Codazzi is in the fourth slot.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Tensor Tensor.WeightedContractions
open Harmonic (X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o) {p : M}

local notation "I₀" => 𝓘(ℝ, X)

theorem dk_eq :
    h.spatial.covJets (h.k_smooth Initial.basis).coarea 1 = h.dkTensor := by
  rw [IsRiemannian.covJets_succ, IsRiemannian.covJets_zero]
  exact (covariantDerivative_changeBasis h.spatial.toSmoothMetric
    (h.k_smooth Initial.basis) (finBasis ℝ X)).symm

theorem dk_entry (a b l : Spatial) (x : Based M) :
    jet h.spatial (h.k_smooth Initial.basis) ![b,l] [a] x =
      entry h.dkTensor Fin.elim0 ![a,b,l] x := by
  change entry (h.spatial.covJets (h.k_smooth Initial.basis).coarea 1)
    Fin.elim0 (Fin.cons a ![b,l]) x = _
  rw [dk_eq]
  have he : (Fin.cons a ![b,l] : Fin 3 → Spatial) = ![a,b,l] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

private def momentumTensor (p : M) : Tensor (TangentSpace I₀ p) 0 1 :=
  contract (0 : Fin 1) (0 : Fin 2)
    ((lower (h.spatial.flat p) (0 : Fin 1) (0 : Fin 3)).symm (h.dkTensor p))

private theorem momentum_entry (x : Based M) (l : Spatial) :
    components x.2 0 1 (momentumTensor h x.1) (Fin.elim0,![l]) =
      ∑ b, ∑ a, inv h.spatial b a x * entry h.dkTensor Fin.elim0 ![a,b,l] x := by
  rw [momentumTensor,contract_components]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [raise_components _ _ (h.spatial.symm x.1)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inv_gram]
  have he : Fin.insertNth (α := fun _ => Spatial) (0 : Fin 3) a
      (Fin.insertNth (α := fun _ => Spatial) (0 : Fin 2) b ![l]) = ![a,b,l] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

private theorem momentum_zero (p : M) : momentumTensor h p = 0 := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  apply (components e.val 0 1).injective
  funext ⟨i,J⟩
  rw [show i = Fin.elim0 from Subsingleton.elim _ _, show J = ![J 0] by
    funext k; fin_cases k; rfl, map_zero, Pi.zero_apply]
  have he := momentum_entry h ⟨p,e.val⟩ (J 0)
  simp only [inv_frame,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] at he
  exact he.trans (h.divergence_zero e (J 0))

theorem momentum (L : List Spatial) (e : Frame h.spatial p) (l : Spatial) :
    ∑ a, jet h.spatial (h.k_smooth Initial.basis) ![a,l] (L ++ [a]) ⟨p,e.val⟩ = 0 := by
  have hA := ordered_sum fun b : Spatial => ordered_sum fun a : Spatial =>
    (((ordered_jet h.spatial (h.k_smooth Initial.basis) ![b,l]).append [a]).inv_mul b a)
  have he := hA.eq (ordered_zero h.spatial) (fun x => by
    simp only [List.nil_append,dk_entry,← momentum_entry,momentum_zero,map_zero,Pi.zero_apply])
    L ⟨p,e.val⟩
  simpa only [inv_frame,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] using he

private theorem lastNormal (a b l : Spatial) :
    MaximalVacuum.slotEmbedding (s := 4) {3} ![a,b,l] = ![a.succ,b.succ,l.succ,0] := by
  let τ : Finset (Fin 4) := {3}
  funext k
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective k
  change Sum.elim (fun _ => (0:Slot)) (Fin.succ ∘ ![a,b,l])
      ((slotOrder τ).symm (slotOrder τ i)) = _
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    have he : slotOrder τ (.inl i) = 3 := Finset.orderEmbOfFin_singleton 3 i
    rw [he]
    rfl
  | inr i =>
    have he : slotOrder τ (.inr i) = (3 : Fin 4).succAbove i :=
      Finset.orderEmbOfFin_compl_singleton_apply (spatial_card τ) i
    rw [he]
    change Fin 3 at i
    fin_cases i <;> rfl

theorem ambient_entry (e : Frame h.spatial p) (a b k l : Slot) :
    components (h.adapted e) 0 4 (h.W 0 p) (Fin.elim0,![a,b,k,l]) =
      h.ambientArray e a b k l := by
  letI := tangent_finite J (j p)
  rw [components_eq_evaluate, ← covariant_apply, h.W_apply 0 p]
  have he : h.adapted e ∘ ![a,b,k,l] =
      ![h.adapted e a,h.adapted e b,h.adapted e k,h.adapted e l] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

private theorem codazzi_entry (e : Frame h.spatial p) (a b l : Spatial) :
    entry (h.U 0 {3}) Fin.elim0 ![a,b,l] ⟨p,e.val⟩ = -(h.dkArray e a b l - h.dkArray e b a l) := by
  rw [entry]
  dsimp only
  rw [h.U_components,lastNormal]
  rw [ambient_entry]
  exact (h.components e).1.singleNormal a b l

private def alt (p : M) : Tensor (TangentSpace I₀ p) 0 3 :=
  letI := tangent_finite I₀ p
  permute (Equiv.swap (0:Fin 3) 1) (h.dkTensor p) - h.dkTensor p

private theorem alt_entry (x : Based M) (a b l : Spatial) :
    components x.2 0 3 (alt h x.1) (Fin.elim0,![a,b,l]) =
      entry h.dkTensor Fin.elim0 ![b,a,l] x - entry h.dkTensor Fin.elim0 ![a,b,l] x := by
  letI := tangent_finite I₀ x.1
  have he : ![a,b,l] ∘ (Equiv.swap (0:Fin 3) 1).symm = ![b,a,l] := by
    funext i
    fin_cases i <;> rfl
  rw [alt, map_sub,Pi.sub_apply,permute_components,he]
  rfl

private theorem codazzi_eq (p : M) : h.U 0 {3} p = alt h p := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  apply (components e.val 0 3).injective
  funext ⟨i,J⟩
  rw [show i = Fin.elim0 from Subsingleton.elim _ _, show J = ![J 0,J 1,J 2] by
    funext k; fin_cases k <;> rfl]
  refine (codazzi_entry h e _ _ _).trans ?_
  rw [neg_sub]
  exact (alt_entry h ⟨p,e.val⟩ _ _ _).symm

theorem codazzi (L : List Spatial) (x : Based M) (a b l : Spatial) :
    jet h.spatial (h.k_smooth Initial.basis) ![b,l] (L ++ [a]) x -
      jet h.spatial (h.k_smooth Initial.basis) ![a,l] (L ++ [b]) x =
      -jet h.spatial (h.U_regular Initial.basis 0 {3}) ![a,b,l] L x := by
  have hA := ((ordered_jet h.spatial (h.k_smooth Initial.basis) ![b,l]).append [a]).sub
    ((ordered_jet h.spatial (h.k_smooth Initial.basis) ![a,l]).append [b])
  refine hA.eq (ordered_jet h.spatial (h.U_regular Initial.basis 0 {3}) ![a,b,l]).neg ?_ L x
  intro y
  simp only [List.nil_append, dk_entry, jet_nil]
  change _ = -(components y.2 0 3 (h.U 0 {3} y.1) (Fin.elim0,![a,b,l]))
  rw [codazzi_eq,alt_entry,neg_sub]

end Curvature.DivCurl.Recovery.Commute
