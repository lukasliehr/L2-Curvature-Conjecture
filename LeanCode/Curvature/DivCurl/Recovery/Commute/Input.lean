import Curvature.DivCurl.Recovery.Commute.Exchange
import Curvature.DivCurl.Recovery.Current.Components

/-!
# Original covector slot in the differentiated second form

Step 2 of `st:a21-intrinsic-recovery:bounds`. Remove the first original
slot of the two-tensor. The remaining labels simultaneously describe all
entries of the current, whatever derivative and input labels are inserted.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Tensor
open Harmonic (X)

def input (t : ℕ) : Fin (2+t) := ⟨t,by omega⟩

private theorem update_extend (J : Fin 2 → Spatial) (L : List Spatial) (b : Spatial) :
    Function.update (extend L J) (input L.length) b = extend L ![b,J 1] := by
  induction L with
  | nil =>
    change Function.update J 0 b = ![b,J 1]
    funext j
    fin_cases j <;> simp
  | cons a L ih =>
    change Function.update (Fin.cons (α := fun _ => Spatial) a (extend L J)) (input L.length).succ b =
      Fin.cons (α := fun _ => Spatial) a (extend L ![b,J 1])
    rw [← Fin.cons_update, ih]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    {g : BilinearField 𝓘(ℝ, X) M} (hg : IsRiemannian 𝓘(ℝ, X) g) {p : M}
    {F : Field X M 0 2} (hF : RegularOn Initial.basis ∞ F univ)

theorem input_components (n : ℕ) (I : Fin (2+n) → Spatial) (e : Frame hg p) :
    ∃ (L : List Spatial) (l : Spatial), L.length = n + 1 ∧ ∀ a b,
      Current.P (input (n+1)) e.val
        (covariantDerivative Initial.basis hg.toSmoothMetric (hg.covJets hF.coarea (n+1)) p)
        a b I = jet hg hF ![b,l] (a::L) ⟨p,e.val⟩ := by
  let s := input (n+1)
  let J := s.insertNth (α := fun _ => Spatial) 0 I
  have H := decompose (s := 2) (t := n+1) J
    (fun t K => ∃ (L : List Spatial) (l : Spatial), L.length = t ∧ ∀ a b,
      entry (hg.covJets hF.coarea (t+1)) Fin.elim0
        (Fin.cons a (Function.update K (input t) b)) ⟨p,e.val⟩ =
        jet hg hF ![b,l] (a::L) ⟨p,e.val⟩)
    (fun L K _ => ⟨L, K 1, rfl, fun a b => by rw [update_extend]; rfl⟩)
  obtain ⟨L,l,hL,h⟩ := H
  refine ⟨L,l,hL,fun a b => ?_⟩
  rw [← h, IsRiemannian.covJets_succ _ _ (n+1)]
  simp only [J,s,Fin.update_insertNth]
  rfl

def cost (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * (((2+n : ℕ) : ℝ) * (3 * 2 ^ n))

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity

theorem input_bound (L : List Spatial) {n : ℕ} (hL : L.length = n + 1)
    (a b l : Spatial) (e : Frame hg p) :
    |jet hg hF ![b,l] (a::L) ⟨p,e.val⟩ - jet hg hF ![b,l] (L ++ [a]) ⟨p,e.val⟩| ≤
      cost n * error hg hF n p := by
  have h := move_bound hg hF ![b,l] [] L a e (n := n) (by simp [hL])
  simp only [List.nil_append] at h
  refine h.trans_eq ?_
  rw [cost,hL]
  ring

end Curvature.DivCurl.Recovery.Commute
