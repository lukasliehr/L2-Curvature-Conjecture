import Curvature.Optical.AngularGeometry.Variation

/-!
# The angular derivative commutes with screen contractions

Part (f) of `st:first-angular:algebra`, for every rank at least two and every ordered
pair of distinct slots. The full angular derivative of a screen tensor differs from the
projected one by terms with a normal slot. After contraction every such term contains
a normal vector in a slot of the original screen tensor and vanishes.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open Function (update)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {r : ℕ}

theorem trace_left {g : Form V} (hg : g.IsInvertible) (hs : ∀ X Y, g X Y = g Y X) (N : V)
    (b : V →L[ℝ] ℝ) :
    ∑ a, g (finBasis ℝ V a) N * b (g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap) =
      b N := by
  conv_rhs => rw [← sum_dual hg hs N]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem trace_right {g : Form V} (hg : g.IsInvertible) (N : V) (b : V →L[ℝ] ℝ) :
    ∑ a, g (g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap) N * b (finBasis ℝ V a) =
      b N := by
  conv_rhs => rw [← (finBasis ℝ V).sum_repr N]
  simp only [map_sum,map_smul,smul_eq_mul,hg.self_apply_inverse]
  rfl

namespace LocalOptics

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ}
    [CompleteSpace V] (ϑ : Θ) {F : V × Θ → V [×(r+2)]→L[ℝ] ℝ} (i : Fin (r+2)) (j : Fin (r+1))

/-- Contraction of the slots `i` and `i.succAbove j` with the inverse metric. -/
def contract (P : LocalOptics V Θ) (i : Fin (r+2)) (j : Fin (r+1))
    (F : V × Θ → V [×(r+2)]→L[ℝ] ℝ) (q : V × Θ) : V [×r]→L[ℝ] ℝ := contr (P.g q.1) i j (F q)

omit [FiniteDimensional ℝ V] in
private theorem insert_proj (hF : P.Screen F) (hq : q ∈ P.R) (X Y : V) (m : Fin r → V) :
    F q (i.insertNth (P.proj q X) (j.insertNth (P.proj q Y) fun k => P.proj q (m k)) :
      Fin (r+2) → V) = F q (i.insertNth X (j.insertNth Y m) : Fin (r+2) → V) := by
  refine hF.congr hq fun k => ?_
  refine Fin.succAboveCases i ?_ (fun k => ?_) k
  · simp [proj_proj hq]
  · refine Fin.succAboveCases j ?_ (fun k => ?_) k <;> simp [proj_proj hq]

/-- The contraction in an arbitrary orthonormal frame of the screen. -/
theorem contract_frame {ι : Type*} [Fintype ι] (hF : P.Screen F) (hq : q ∈ P.R) {e : ι → V}
    (he : ∀ X, P.proj q X = ∑ A, P.g q.1 X (e A) • e A) (m : Fin r → V) :
    P.contract i j F q m =
      ∑ A, F q (i.insertNth (e A) (j.insertNth (e A) m) : Fin (r+2) → V) := by
  rw [contract,contr_apply,trace_eq (g := P.g q.1) (laws hq).invertible (laws hq).symm he
    fun X Y => ?_]
  · rfl
  · rw [pairForm_apply,pairForm_apply,← insert_proj i j hF hq,← insert_proj i j hF hq X]
    simp only [proj_proj hq]

theorem screen_contract (hF : P.Screen F) : P.Screen (P.contract i j F) where
  smooth := by
    have h2 (a) : P.Smooth (fun q => slots i j (finBasis ℝ V a)
        ((P.g q.1).inverse ((finBasis ℝ V).coord a).toContinuousLinearMap) (F q)) := by
      have h1 : P.Smooth (fun q => curry V i (F q)) := Patch.Smooth.clm
        (F := V [×(r+2)]→L[ℝ] ℝ) (G := V →L[ℝ] V [×(r+1)]→L[ℝ] ℝ) (curry V i) hF.smooth
      have h1' : P.Smooth (fun q => curry V j (curry V i (F q) (finBasis ℝ V a))) :=
        Patch.Smooth.clm (F := V [×(r+1)]→L[ℝ] ℝ) (G := V →L[ℝ] V [×r]→L[ℝ] ℝ) (curry V j)
          (h1.at (finBasis ℝ V a))
      exact h1'.apply ((Patch.Smooth.lift P.toLocalMetric.smooth_inverse).at _)
    have h3 := Patch.Smooth.sum (s := Finset.univ) fun a _ => h2 a
    refine Patch.Smooth.congr h3 fun q _ => ?_
    rw [contract,contr,sum_apply]
  bar_eq q hq := ContinuousMultilinearMap.ext fun m => by
    rw [bar_apply]
    simp only [contract,contr_apply,trace,pairForm_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← insert_proj i j hF hq]
    simp only [proj_proj hq]
    exact insert_proj i j hF hq _ _ m

/-- `𝔡` commutes with the contraction of two arbitrary distinct slots. -/
theorem dang_contract (hF : P.Screen F) (hq : q ∈ P.R) :
    P.dang ϑ (P.contract i j F) q = P.contract i j (P.dang ϑ F) q := by
  have hL := laws hq
  have hd : dot ϑ (P.contract i j F) q = contr (P.g q.1) i j (dot ϑ F q) :=
    Patch.dot_fiber ϑ (fun z => contr (P.g z) i j) hF.smooth hq
  ext m
  have hr := DFunLike.congr_fun ((screen_contract i j (hF.dang ϑ)).bar_eq q hq) m
  rw [← hr,bar_apply,dang_eq ϑ (screen_contract i j hF) hq,pull_apply,hd]
  simp only [contract,contr_apply,trace,pairForm_apply]
  set m' : Fin r → V := fun k => P.proj q (m k) with hm'
  set E := finBasis ℝ V
  let E' := fun a => (P.g q.1).inverse (E.coord a).toContinuousLinearMap
  have hN (X Y : V) : F q (i.insertNth X (j.insertNth (P.N q) m') : Fin (r+2) → V) = 0 ∧
      F q (i.insertNth (P.N q) (j.insertNth Y m') : Fin (r+2) → V) = 0 := by
    constructor
    · rw [← insert_proj i j hF hq,proj_N hq]
      exact (F q).map_coord_zero (i.succAbove j) (by simp)
    · rw [← insert_proj i j hF hq,proj_N hq]
      exact (F q).map_coord_zero i (by simp)
  have h (a) : dot ϑ F q (i.insertNth (E a) (j.insertNth (E' a) m') : Fin (r+2) → V) =
      P.dang ϑ F q (i.insertNth (E a) (j.insertNth (E' a) m') : Fin (r+2) → V) -
      (P.g q.1 (E a) (P.N q) * pairForm (F q) i j m' (P.W ϑ q) (E' a) +
        P.g q.1 (E' a) (P.N q) * (pairForm (F q) i j m').flip (P.W ϑ q) (E a)) := by
    rw [dot_split ϑ hF hq,Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ j]
    congr 1
    have hz : ∑ k, P.g q.1 ((i.insertNth (E a) (j.insertNth (E' a) m') : Fin (r+2) → V)
        (i.succAbove (j.succAbove k))) (P.N q) * F q (update (i.insertNth (E a)
          (j.insertNth (E' a) m') : Fin (r+2) → V) (i.succAbove (j.succAbove k)) (P.W ϑ q)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove,
          show P.g q.1 (m' k) (P.N q) = 0 from hL.pair_N (m k),zero_mul]
    rw [hz,add_zero,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_same,Fin.update_insertNth,← Fin.insertNth_update,Fin.update_insertNth]
    rfl
  have h1 := trace_left hL.invertible hL.symm (P.N q) (pairForm (F q) i j m' (P.W ϑ q))
  have h2 := trace_right hL.invertible (P.N q) ((pairForm (F q) i j m').flip (P.W ϑ q))
  rw [show pairForm (F q) i j m' (P.W ϑ q) (P.N q) = 0 from (hN _ 0).1] at h1
  rw [show (pairForm (F q) i j m').flip (P.W ϑ q) (P.N q) = 0 from (hN 0 _).2] at h2
  change ∑ a, dot ϑ F q (i.insertNth (E a) (j.insertNth (E' a) m') : Fin (r+2) → V) =
    ∑ a, P.dang ϑ F q (i.insertNth (E a) (j.insertNth (E' a) m') : Fin (r+2) → V)
  simp only [h]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change ∑ a, P.g q.1 (E a) (P.N q) * pairForm (F q) i j m' (P.W ϑ q) (E' a) = 0 at h1
  change ∑ a, P.g q.1 (E' a) (P.N q) * (pairForm (F q) i j m').flip (P.W ϑ q) (E a) = 0 at h2
  rw [h1,h2,add_zero,sub_zero]

omit [FiniteDimensional ℝ V] in
/-- The matrix product is a sum over an orthonormal screen frame. -/
theorem mul_frame {ι : Type*} [Fintype ι] (hq : q ∈ P.R) {e : ι → V}
    (he : ∀ X, P.proj q X = ∑ B, P.g q.1 X (e B) • e B) {A C : Form V}
    (hA : ∀ X Y, A X (P.proj q Y) = A X Y) (X Y : V) :
    P.mul q A C X Y = ∑ B, A X (e B) * C (e B) Y := by
  have hs : P.sharp q (A X) = ∑ B, A X (e B) • e B := by
    have hp : P.proj q (P.sharp q (A X)) = P.sharp q (A X) :=
      (laws hq).sharp_proj fun Z => hA X Z
    rw [← hp,he]
    exact Finset.sum_congr rfl fun B _ => by
      rw [show P.g q.1 (P.sharp q (A X)) (e B) = _ from (laws hq).sharp_pair _ _]
  rw [mul_apply,hs]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]

omit [FiniteDimensional ℝ V] in
theorem mulV_frame {ι : Type*} [Fintype ι] (hq : q ∈ P.R) {e : ι → V}
    (he : ∀ X, P.proj q X = ∑ B, P.g q.1 X (e B) • e B) {A : Form V} {a : V →L[ℝ] ℝ}
    (ha : ∀ Y, a (P.proj q Y) = a Y) (X : V) :
    P.mulV q A a X = ∑ B, A X (e B) * a (e B) := by
  have hs : P.sharp q a = ∑ B, a (e B) • e B := by
    have hp : P.proj q (P.sharp q a) = P.sharp q a := (laws hq).sharp_proj ha
    rw [← hp,he]
    exact Finset.sum_congr rfl fun B _ => by
      rw [show P.g q.1 (P.sharp q a) (e B) = _ from (laws hq).sharp_pair _ _]
  rw [mulV_apply,hs]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun B _ => mul_comm _ _

end LocalOptics
end Curvature.Optical.AngularGeometry
