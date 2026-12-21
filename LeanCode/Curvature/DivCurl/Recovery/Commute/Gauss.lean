import Curvature.DivCurl.Recovery.Commute.Constraints

/-!
# Differentiating the Gauss identity

In `st:a21-intrinsic-recovery:bounds`, expand all ordered derivatives of
the two products of the second form. The curvature term has no further
contractions, and the two products only permute the original slots.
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

private theorem allSpatial (a b k l : Spatial) :
    MaximalVacuum.slotEmbedding (s := 4) ∅ ![a,b,k,l] = ![a.succ,b.succ,k.succ,l.succ] := by
  let τ : Finset (Fin 4) := ∅
  have he (i : Fin 4) : slotOrder τ (.inr i) = i := by
    exact (congrFun (Finset.orderEmbOfFin_unique (spatial_card τ)
      (f := id) (by simp [τ]) strictMono_id) i).symm
  funext i
  have hi : (slotOrder τ).symm i = .inr i := (Equiv.symm_apply_eq _).mpr (he i).symm
  change Sum.elim (fun _ => (0:Slot)) (Fin.succ ∘ ![a,b,k,l]) ((slotOrder τ).symm i) = _
  rw [hi]
  fin_cases i <;> rfl

private def crossed (p : M) : Tensor (TangentSpace I₀ p) 0 4 :=
  letI := tangent_finite I₀ p
  permute (Equiv.swap (1:Fin 4) 2) (product (h.kTensor p) (h.kTensor p))

private theorem crossed_entry (x : Based M) (a b k l : Spatial) :
    components x.2 0 4 (crossed h x.1) (Fin.elim0,![a,b,k,l]) =
      entry h.kTensor Fin.elim0 ![a,k] x * entry h.kTensor Fin.elim0 ![b,l] x := by
  letI := tangent_finite I₀ x.1
  have he : ![a,b,k,l] ∘ (Equiv.swap (1:Fin 4) 2).symm = Fin.append ![a,k] ![b,l] := by
    funext i
    fin_cases i <;> rfl
  rw [crossed,permute_components,he]
  conv_lhs => rw [show (Fin.elim0 : Fin 0 → Spatial) =
    Fin.append (Fin.elim0 : Fin 0 → Spatial) (Fin.elim0 : Fin 0 → Spatial) from
    Subsingleton.elim _ _]
  exact product_components x.2 (h.kTensor x.1) (h.kTensor x.1) Fin.elim0 Fin.elim0 ![a,k] ![b,l]

private def gaussTensor (p : M) : Tensor (TangentSpace I₀ p) 0 4 :=
  letI := tangent_finite I₀ p
  (show Tensor (TangentSpace I₀ p) 0 4 from h.U 0 ∅ p) +
    permute (Equiv.swap (2:Fin 4) 3) (crossed h p) - crossed h p

private theorem gauss_entry (x : Based M) (a b k l : Spatial) :
    components x.2 0 4 (gaussTensor h x.1) (Fin.elim0,![a,b,k,l]) =
      entry (h.U 0 ∅) Fin.elim0 ![a,b,k,l] x +
        entry h.kTensor Fin.elim0 ![a,l] x * entry h.kTensor Fin.elim0 ![b,k] x -
        entry h.kTensor Fin.elim0 ![a,k] x * entry h.kTensor Fin.elim0 ![b,l] x := by
  letI := tangent_finite I₀ x.1
  have he : ![a,b,k,l] ∘ (Equiv.swap (2:Fin 4) 3).symm = ![a,b,l,k] := by
    funext i
    fin_cases i <;> rfl
  rw [gaussTensor,map_sub,map_add,Pi.sub_apply,Pi.add_apply,permute_components,he,
    crossed_entry,crossed_entry]
  rfl

private theorem gauss_eq (p : M) : h.spatial.jetTensor 0 p = gaussTensor h p := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  apply (components e.val 0 4).injective
  funext ⟨i,J⟩
  rw [show i = Fin.elim0 from Subsingleton.elim _ _, show J = ![J 0,J 1,J 2,J 3] by
    funext k; fin_cases k <;> rfl]
  refine Eq.trans ?_ (gauss_entry h ⟨p,e.val⟩ _ _ _ _).symm
  change components e.val 0 4 (h.spatial.curvatureTensor p) _ = _
  rw [components_eq_evaluate, h.spatial.curvatureTensor_apply]
  simp only [entry,h.U_components,h.k_component]
  rw [allSpatial,ambient_entry]
  change curvature h.spatial e (J 0) (J 1) (J 2) (J 3) =
    h.ambientArray e (J 0).succ (J 1).succ (J 2).succ (J 3).succ +
    h.kBlock e (J 0) (J 3) * h.kBlock e (J 1) (J 2) -
    h.kBlock e (J 0) (J 2) * h.kBlock e (J 1) (J 3)
  rw [(h.components e).1.gauss]
  ring

theorem gauss (L : List Spatial) (x : Based M) (a b k l : Spatial) :
    jet h.spatial (curvature_regular h.spatial) ![a,b,k,l] L x =
      jet h.spatial (h.U_regular Initial.basis 0 ∅) ![a,b,k,l] L x +
      prod (jet h.spatial (h.k_smooth Initial.basis) ![a,l])
        (jet h.spatial (h.k_smooth Initial.basis) ![b,k]) L x -
      prod (jet h.spatial (h.k_smooth Initial.basis) ![a,k])
        (jet h.spatial (h.k_smooth Initial.basis) ![b,l]) L x := by
  have hk := ordered_jet h.spatial (h.k_smooth Initial.basis)
  have hA := ((ordered_jet h.spatial (h.U_regular Initial.basis 0 ∅) ![a,b,k,l]).add
    ((hk ![a,l]).prod (hk ![b,k]))).sub ((hk ![a,k]).prod (hk ![b,l]))
  refine (ordered_jet h.spatial (curvature_regular h.spatial) ![a,b,k,l]).eq hA ?_ L x
  intro y
  simp only [prod_nil,jet_nil]
  change components y.2 0 4 (h.spatial.jetTensor 0 y.1) (Fin.elim0,![a,b,k,l]) = _
  rw [gauss_eq h,gauss_entry]
  rfl

theorem gauss_bound (t : ℕ) (p : M) :
    length h.spatial (curvature_regular h.spatial) t p ≤ 3 ^ (4+t) *
      (length h.spatial (h.U_regular Initial.basis 0 ∅) t p +
        2 * (2^t * convolution (fun i => length h.spatial (h.k_smooth Initial.basis) i p)
          (fun j => length h.spatial (h.k_smooth Initial.basis) j p) t)) := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  let A (i) := length h.spatial (h.k_smooth Initial.basis) i p
  have ha : ∀ i, 0 ≤ A i := length_nonneg h.spatial _ p
  have hc : 0 ≤ convolution A A t := convolution_nonneg ha ha _
  refine norm_le_of_jet_bound h.spatial (curvature_regular h.spatial) t e
    (add_nonneg (length_nonneg _ _ _ _) (mul_nonneg (by norm_num)
      (mul_nonneg (by positivity) hc))) ?_
  intro J L hL
  have hp (I K : Fin 2 → Spatial) :
      |prod (jet h.spatial (h.k_smooth Initial.basis) I)
        (jet h.spatial (h.k_smooth Initial.basis) K) L ⟨p,e.val⟩| ≤
        2 ^ L.length * convolution A A L.length := by
    refine abs_prod_le _ _ _ _ fun P Q he => ?_
    exact (mul_le_mul (abs_jet_le _ _ _ _ e) (abs_jet_le _ _ _ _ e)
      (abs_nonneg _) (Real.sqrt_nonneg _)).trans (le_convolution ha ha he)
  rw [show J = ![J 0,J 1,J 2,J 3] by funext i; fin_cases i <;> rfl,gauss,← hL]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_jet_le h.spatial _ _ _ e) (hp _ _))) (hp _ _)).trans_eq ?_)
  rw [two_mul,← add_assoc]
  rfl

end Curvature.DivCurl.Recovery.Commute
