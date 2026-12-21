import Curvature.DivCurl.Recovery.Restrict.Equation
import Curvature.DivCurl.Recovery.Commute.Exchange

/-!
# All spatial derivatives of the restricted ambient tensors

For `st:a21-intrinsic-recovery:bounds`, keep the ambient order and the
number of subsequent spatial derivatives separate. A single recurrence
bounds their sum of lengths by two terms of the same total weight.
-/

open Module Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Tensor Tensor.WeightedContractions Recovery.Commute
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)

def uJet (a t : ℕ) (p : M) : ℝ :=
  ∑ τ, length h.spatial (h.U_regular Initial.basis a τ) t p

theorem uJet_nonneg (a : ℕ) (p : M) (t : ℕ) : 0 ≤ h.uJet a t p :=
  Finset.sum_nonneg fun _ _ => length_nonneg h.spatial _ p t

theorem uJet_zero (a : ℕ) : h.uJet a 0 = h.u a := rfl

theorem uJet_continuous (a t : ℕ) : Continuous (h.uJet a t) :=
  continuous_finsetSum _ fun τ _ =>
    h.spatial.continuous_tensorNorm_regular
      (h.spatial.covJets_regular (h.U_regular Initial.basis a τ).coarea t)

theorem U_length_le_uJet (a t : ℕ) (τ : Finset (Fin (4+a))) (p : M) :
    length h.spatial (h.U_regular Initial.basis a τ) t p ≤ h.uJet a t p :=
  Finset.single_le_sum (f := fun σ => length h.spatial (h.U_regular Initial.basis a σ) t p)
    (fun _ _ => length_nonneg h.spatial _ p t) (Finset.mem_univ _)

theorem abs_slotJet_le (a : ℕ) (w : Fin (4+a) → Slot) (L : List Spatial)
    {p : M} (e : Frame h.spatial p) : |h.slotJet a w L ⟨p,e.val⟩| ≤ h.uJet a L.length p :=
  (abs_jet_le h.spatial (h.U_regular Initial.basis a (slotNormals w))
    (freeIndices w) L e).trans (h.U_length_le_uJet _ _ _ p)

def uError (a t : ℕ) (p : M) : ℝ :=
  convolution (fun b => length h.spatial (h.k_smooth Initial.basis) b p)
    (fun d => h.uJet a d p) t

theorem uError_nonneg (a t : ℕ) (p : M) : 0 ≤ h.uError a t p :=
  convolution_nonneg (length_nonneg _ _ p) (h.uJet_nonneg a p) t

theorem oldSlot_bound (a : ℕ) (τ : Finset (Fin (4+a))) (v : Fin (4+a-τ.card) → Spatial)
    (i : Spatial) (l : Fin (4+a)) (L : List Spatial) {p : M} (e : Frame h.spatial p) :
    |h.oldSlot a τ v i l L ⟨p,e.val⟩| ≤ 3 * (2^L.length * h.uError a L.length p) := by
  have hp (c : Spatial) (w : Fin (4+a) → Slot) :
      |prod (h.secondJet i c) (h.slotJet a w) L ⟨p,e.val⟩| ≤ 2^L.length * h.uError a L.length p := by
    refine abs_prod_le _ _ _ _ fun P Q hpq => ?_
    exact (mul_le_mul (abs_jet_le _ (h.k_smooth Initial.basis) ![i,c] P e)
      (h.abs_slotJet_le a w Q e) (abs_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_convolution (length_nonneg h.spatial (h.k_smooth Initial.basis) p)
          (h.uJet_nonneg a p) hpq)
  unfold oldSlot
  cases (slotOrder τ).symm l with
  | inl k =>
    simp only [Sum.elim_inl, inv_frame,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => hp b _).trans_eq ?_)
    simp [Spatial]
  | inr k =>
    simp only [Sum.elim_inr]
    exact (hp _ _).trans (le_mul_of_one_le_left
      (mul_nonneg (by positivity) (h.uError_nonneg _ _ _)) (by norm_num))

def restrictionCost (a t : ℕ) : ℝ :=
  2^(4+a) * (3^(4+a+(t+1)) * (1 + ((4+a:ℕ) : ℝ) * (3 * 2^t)))

theorem restrictionCost_nonneg (a t : ℕ) : 0 ≤ restrictionCost a t := by
  unfold restrictionCost
  positivity

theorem uJet_succ_le (a t : ℕ) (p : M) :
    h.uJet a (t+1) p ≤ restrictionCost a t * (h.uJet (a+1) t p + h.uError a t p) := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  let W := h.uJet (a+1) t p
  let V := h.uError a t p
  let D := ((4+a:ℕ) : ℝ) * (3 * 2^t)
  have hw : 0 ≤ W := h.uJet_nonneg _ _ _
  have hv : 0 ≤ V := h.uError_nonneg _ _ _
  have hd : 0 ≤ D := by unfold D; positivity
  have ht (τ : Finset (Fin (4+a))) :
      length h.spatial (h.U_regular Initial.basis a τ) (t+1) p ≤
        3^(4+a+(t+1)) * (1+D) * (W+V) := by
    have hc : W + D * V ≤ (1+D)*(W+V) := by nlinarith only [hv,mul_nonneg hd hw]
    rw [mul_assoc]
    refine (norm_le_of_jet_bound _ (h.U_regular Initial.basis a τ) (t+1) e
      (add_nonneg hw (mul_nonneg hd hv)) ?_).trans
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hc (by positivity) (by positivity))
    intro v L hL
    cases L using List.reverseRecOn with
    | nil => simp at hL
    | append_singleton L i =>
      have he : L.length = t := by simpa using hL
      rw [h.restrict_equation a τ v i L]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · unfold W; rw [← he]; exact h.abs_slotJet_le (a+1) _ L e
      · refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun l _ => h.oldSlot_bound a τ v i l L e).trans_eq ?_)
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he]
        unfold D V
        ring
  exact (Finset.sum_le_sum fun τ _ => ht τ).trans_eq (by simp [restrictionCost,D,V,W,mul_assoc])

end Curvature.DivCurl.MaximalVacuum
