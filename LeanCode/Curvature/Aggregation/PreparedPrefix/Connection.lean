import Curvature.Aggregation.SignedPrefix.Physical

/-!
# The slice connection in an adapted frame

For Lemma `st:fd147-1:angular`, the connection estimate in field (2) of
`st:fm147-2:physical-data`. The entry `w_{ikl} = g_t(∇_{E_i}E_k,E_l)` is a coefficient of the
spacetime connection in the frame `(T,E₁,E₂,E₃)`, also at the time faces. It is skew in `k,l`. So a
diagonal entry vanishes and any other entry is one signed entry of the strict upper triangle in
field (3) of a prepared buffer. Its slice gradient has the length of its three spatial frame
derivatives. The two suprema of that field bound the sum of the two norms by `η`.
-/

open MeasureTheory Set Manifold
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation

open Angular (Space)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (SliceFrame Upper)
open Optical.PhaseSlab (sliceVolume slice_nonneg)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (F : SliceFrame D) (i k l : Fin 3)

/-- The entries of the slice connection are coefficients of the spacetime connection. -/
theorem frameEntry_conn {q : ℝ × Space} (hq : q.1 ∈ J.carrier) :
    frameEntry F i k l q = F.conn i.succ k.succ l.succ q :=
  (frameEntry_eq F i k l hq).trans (F.nabla_component hq k i l)

/-- The entries are skew in the last two indices, and `w_{ikk} = 0`. -/
theorem frameEntry_skew {q : ℝ × Space} (hq : q.1 ∈ J.carrier) :
    frameEntry F i k l q = -frameEntry F i l k q ∧ frameEntry F i k k q = 0 := by
  rw [frameEntry_conn F i k l hq,frameEntry_conn F i l k hq,frameEntry_conn F i k k hq]
  exact ⟨F.conn_skew hq _ _ _,F.conn_self hq _ _⟩

/-- At every point of the slab an entry and the length of its slice gradient are at most the lengths
of the strict upper triangle and of its slice gradients. -/
theorem frameEntry_pointwise {q : ℝ × Space} (hq : q.1 ∈ J.carrier) :
    |frameEntry F i k l q| ≤ SliceFrame.size F.upper q ∧
      D.length q (D.grad q (frameEntry F i k l)) ≤ SliceFrame.dsize D F.upper q := by
  have key (I : Fin 3 × Upper) : |F.upper I q| ≤ SliceFrame.size F.upper q ∧
      D.length q (D.grad q (F.upper I)) ≤ SliceFrame.dsize D F.upper q := by
    refine ⟨?_,Real.sqrt_le_sqrt ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun I => F.upper I q ^ 2)
        (fun I _ => sq_nonneg _) (Finset.mem_univ I))
    · exact Finset.single_le_sum
        (f := fun I => D.slice q (D.grad q (F.upper I)) (D.grad q (F.upper I)))
        (fun I _ => slice_nonneg hq _) (Finset.mem_univ I)
  have hg (k l : Fin 3) : D.grad q (frameEntry F i k l) =
      D.grad q (F.conn i.succ k.succ l.succ) :=
    congrArg (fun f : Space → ℝ => gradient 𝓘(ℝ,Space) (D.h q.1) f q.2)
      (funext fun x => frameEntry_conn F i k l (q := (q.1,x)) hq)
  have hs (k l : Fin 3) : D.grad q (frameEntry F i k l) = -D.grad q (frameEntry F i l k) :=
    D.grad_neg fun x => (frameEntry_skew F i k l (q := (q.1,x)) hq).1
  have hl (k l : Fin 3) (h : l < k) : |frameEntry F i k l q| ≤ SliceFrame.size F.upper q ∧
      D.length q (D.grad q (frameEntry F i k l)) ≤ SliceFrame.dsize D F.upper q := by
    rw [hg,frameEntry_conn F i k l hq]
    exact key (i,⟨(l.succ,k.succ),Fin.succ_lt_succ_iff.mpr h⟩)
  rcases lt_trichotomy k l with h | rfl | h
  · rw [(frameEntry_skew F i k l hq).1,abs_neg,hs k l]
    refine ⟨(hl l k h).1,le_trans (le_of_eq ?_) (hl l k h).2⟩
    change √(D.slice q (-_) (-_)) = √(D.slice q _ _)
    rw [map_neg,map_neg,neg_apply,neg_neg]
  · have h₀ : D.grad q (frameEntry F i k k) = 0 := by
      have h : (2:ℝ) • D.grad q (frameEntry F i k k) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr (hs k k)
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    rw [(frameEntry_skew F i k k hq).2,h₀,abs_zero]
    refine ⟨Real.sqrt_nonneg _,le_trans (le_of_eq ?_) (Real.sqrt_nonneg _)⟩
    change √(D.slice q 0 0) = 0
    rw [map_zero,Real.sqrt_zero]
  · exact hl k l h

/-- The connection estimate of field (2) for a frame with field (3) of a prepared buffer. At every
time of the slab `‖w_{ikl}‖ + ‖|d_xw_{ikl}|‖ ≤ η` in `L²(dμ_t)`, for each entry separately. -/
theorem SliceFrame.entry_le {η : ℝ} {F : SliceFrame D} (hF : F.Small η) (i k l : Fin 3) {t : ℝ}
    (ht : t ∈ J.carrier) :
    eLpNorm (fun x => frameEntry F i k l (t,x)) 2 (sliceVolume D t) +
      eLpNorm (fun x => D.length (t,x) (D.grad (t,x) (frameEntry F i k l))) 2 (sliceVolume D t) ≤
        ENNReal.ofReal η := by
  have h (x : Space) := frameEntry_pointwise F i k l (q := (t,x)) ht
  refine le_trans (add_le_add ?_ ?_) hF.spatial
  · refine (eLpNorm_mono_real fun x => (h x).1).trans ?_
    exact le_iSup₂ (f := fun t (_ : t ∈ J.carrier) =>
      eLpNorm (fun x => SliceFrame.size F.upper (t,x)) 2 (sliceVolume D t)) t ht
  · refine (eLpNorm_mono_real (g := fun x => F.dframe F.upper (t,x)) fun x => ?_).trans ?_
    · rw [Real.norm_of_nonneg (show 0 ≤ D.length (t,x) _ from Real.sqrt_nonneg _)]
      refine (h x).2.trans (le_trans (le_of_eq ?_) (F.dspace_le_dframe _ _))
      exact (F.dspace_eq (fun I => F.conn_smooth _ _ _) (p := (t,x)) ht).symm
    · exact le_iSup₂ (f := fun t (_ : t ∈ J.carrier) =>
        eLpNorm (fun x => F.dframe F.upper (t,x)) 2 (sliceVolume D t)) t ht

end Curvature.Aggregation
