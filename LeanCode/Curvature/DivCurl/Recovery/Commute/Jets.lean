import Curvature.DivCurl.Recovery.Commute.Product

/-!
# Components and lengths of ordered covariant jets

For `st:a21-intrinsic-recovery:bounds`, prepend a list of derivative
labels to the original tensor indices. Entrywise bounds and full
tensor bounds differ by at most a constant depending on the rank.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Tensor
open Harmonic (X)

def extend {s : ℕ} : (L : List Spatial) → (Fin s → Spatial) → Fin (s + L.length) → Spatial
  | [], J => J
  | a::L, J => Fin.cons a (extend L J)

theorem decompose {s t : ℕ} (I : Fin (s+t) → Spatial)
    (Q : (r : ℕ) → (Fin (s+r) → Spatial) → Prop)
    (h : ∀ (L : List Spatial) (J : Fin s → Spatial), L.length = t → Q L.length (extend L J)) :
    Q t I := by
  induction t generalizing Q with
  | zero => exact h [] I rfl
  | succ t ih =>
    rw [← Fin.cons_self_tail I]
    exact ih (Fin.tail I) (fun r J => Q (r+1) (Fin.cons (I 0) J))
      (fun L J he => h (I 0 :: L) J (by simpa using he))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    {g : BilinearField 𝓘(ℝ, X) M} (hg : IsRiemannian 𝓘(ℝ, X) g) {s : ℕ} {p : M}

theorem inv_frame (e : Frame hg p) (i j : Spatial) :
    inv hg i j ⟨p,e.val⟩ = if i = j then 1 else 0 := by
  have he : Matrix.of (fun i j => hg.flat p (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply]
    exact e.property _ _
  rw [inv,entry,SmoothMetric.inverseTensorField]
  dsimp only
  rw [inverseTensor_components _ _ _ (hg.symm p), he, inv_one]
  exact Matrix.one_apply

theorem abs_entry_le {r : ℕ} (F : Field X M r s) (I : Fin r → Spatial)
    (J : Fin s → Spatial) (e : Frame hg p) :
    |entry F I J ⟨p,e.val⟩| ≤ hg.tensorNorm (F p) := by
  rw [tensorNorm_components hg e F]
  apply le_of_sq_le_sq _ (arrayNorm_nonneg _)
  rw [sq_abs, arrayNorm_sq]
  exact Finset.single_le_sum (f := fun z => components e.val r s (F p) z ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (I,J))

theorem norm_le_of_entry_bound (F : Field X M 0 s) (e : Frame hg p) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ J, |entry F Fin.elim0 J ⟨p,e.val⟩| ≤ C) :
    hg.tensorNorm (F p) ≤ 3 ^ s * C := by
  rw [tensorNorm_components hg e F]
  apply le_of_sq_le_sq _ (by positivity)
  rw [arrayNorm_sq,mul_pow]
  calc
    _ ≤ ∑ _ : Tensor.Index Spatial 0 s, C ^ 2 := by
      refine Finset.sum_le_sum fun ⟨I,J⟩ _ => ?_
      rw [show I = Fin.elim0 from Subsingleton.elim _ _]
      exact sq_le_sq.mpr ((h J).trans (le_abs_self _))
    _ = (3:ℝ) ^ s * C ^ 2 := by
      simp [Tensor.Index,Spatial]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) (sq_nonneg _)

variable {F : Field X M 0 s} (hF : RegularOn Initial.basis ∞ F univ)

theorem jets_regular (t : ℕ) :
    RegularOn Initial.basis ∞ (hg.covJets hF.coarea t) univ := by
  induction t with
  | zero => exact hF
  | succ t ih =>
    rw [IsRiemannian.covJets_succ]
    exact smooth_covariantDerivative hg.toSmoothMetric isOpen_univ ih

def jet (J : Fin s → Spatial) (L : List Spatial) : Based M → ℝ :=
  entry (hg.covJets hF.coarea L.length) Fin.elim0 (extend L J)

theorem jet_nil (J : Fin s → Spatial) (x : Based M) :
    jet hg hF J [] x = entry F Fin.elim0 J x := rfl

theorem ordered_jet (J : Fin s → Spatial) : Ordered hg (jet hg hF J) := by
  intro L x a γ h
  have hd := h.deriv (jets_regular hg hF L.length) Fin.elim0 (extend L J)
  rw [← IsRiemannian.covJets_succ] at hd
  exact hd

theorem abs_jet_le (J : Fin s → Spatial) (L : List Spatial) (e : Frame hg p) :
    |jet hg hF J L ⟨p,e.val⟩| ≤ hg.tensorNorm (hg.covJets hF.coarea L.length p) :=
  abs_entry_le hg _ _ _ e

theorem norm_le_of_jet_bound (t : ℕ) (e : Frame hg p) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (J : Fin s → Spatial) (L : List Spatial), L.length = t →
      |jet hg hF J L ⟨p,e.val⟩| ≤ C) :
    hg.tensorNorm (hg.covJets hF.coarea t p) ≤ 3 ^ (s+t) * C := by
  refine norm_le_of_entry_bound hg _ e hC fun I => ?_
  exact decompose I (fun t I => |entry (hg.covJets hF.coarea t) Fin.elim0 I ⟨p,e.val⟩| ≤ C)
    (fun L J he => h J L he)

theorem jet_append (J : Fin s → Spatial) (P Q : List Spatial) (x : Based M) :
    jet hg hF J (P ++ Q) x = jet hg (jets_regular hg hF Q.length) (extend Q J) P x :=
  ((ordered_jet hg hF J).append Q).eq (ordered_jet hg _ _) (fun _ => rfl) P x

theorem abs_jet_shift_le (t : ℕ) (J : Fin (s+t) → Spatial) (L : List Spatial)
    (e : Frame hg p) :
    |jet hg (jets_regular hg hF t) J L ⟨p,e.val⟩| ≤
      hg.tensorNorm (hg.covJets hF.coarea (L.length + t) p) := by
  refine decompose J (fun r I => |jet hg (jets_regular hg hF r) I L ⟨p,e.val⟩| ≤
    hg.tensorNorm (hg.covJets hF.coarea (L.length+r) p)) ?_
  intro Q J' _
  rw [← jet_append,← List.length_append]
  exact abs_jet_le hg hF J' _ e

end Curvature.DivCurl.Recovery.Commute
