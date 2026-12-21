import Curvature.Harmonic.Exterior.Orders.Remainder

/-!
# A single list for all exterior error terms

For each order, concatenate the finite expansions of the two systems.
The scalar coefficient bound is uniform over the given inverse-matrix
box. The list and the bound are chosen before the fields.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Calculus.ProductDerivative (Index Field Word Component Factor Term Expression Data
  HasExpansion coefficient step ordered total)
open RicciCoordinates (Mat part axis grad)


abbrev Terms := List (List Factor)

def cost (L : Terms) (G J : Field) (x : X) := (L.map fun l => |product G J l x|).sum

def Valid (d : ℕ) (L : Terms) : Prop :=
  ∀ l ∈ L, (l.map Factor.degree).sum = d ∧ 2 ≤ l.length

theorem cost_nonneg (L : Terms) (G J : Field) (x : X) : 0 ≤ cost L G J x := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact add_nonneg (abs_nonneg _) ih

theorem cost_append (L K : Terms) (G J : Field) (x : X) :
    cost (L++K) G J x = cost L G J x + cost K G J x := by simp [cost]

theorem Valid.append {L K : Terms} {d : ℕ} (h : Valid d L) (h' : Valid d K) :
    Valid d (L++K) :=
  fun l hl => (List.mem_append.mp hl).elim (h l) (h' l)

theorem coefficient_bound (c : Calculus.ProductDerivative.Coeff) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Index × Index → ℝ, (∀ i, |z i| ≤ A) →
      |MvPolynomial.eval z c| ≤ B := by
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨|a|,abs_nonneg _,fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨b,hb,hb'⟩ := hp
    obtain ⟨c,hc,hc'⟩ := hq
    exact ⟨b+c,by positivity,fun z hz => by
      rw [map_add]; exact (abs_add_le ..).trans (add_le_add (hb' z hz) (hc' z hz))⟩
  | mul_X p i hp =>
    obtain ⟨b,hb,hb'⟩ := hp
    exact ⟨b*A,by positivity,fun z hz => by
      rw [map_mul,MvPolynomial.eval_X,abs_mul]
      exact mul_le_mul (hb' z hz) (hz i) (abs_nonneg _) hb⟩

def Box (G : Field) (x : X) (A : ℝ) : Prop := ∀ i j, |(G x)⁻¹ i j| ≤ A

theorem total_bound (l : List Term) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ G J x, Box G x A →
      |total l G J x| ≤ B * cost (l.map Term.factors) G J x := by
  induction l with
  | nil => exact ⟨0,le_rfl,fun _ _ _ _ => by simp [total]⟩
  | cons m l ih =>
    obtain ⟨b,hb,hb'⟩ := coefficient_bound m.coeff hA
    obtain ⟨c,hc,hc'⟩ := ih
    refine ⟨b+c,by positivity,fun G J x hx => ?_⟩
    have H : |coefficient m.coeff G J x| ≤ b := hb' _ fun i => hx i.1 i.2
    rw [Calculus.ProductDerivative.total_cons,Pi.add_apply]
    apply (abs_add_le _ _).trans
    change |coefficient m.coeff G J x * product G J m.factors x| + _ ≤
      (b+c) * (|product G J m.factors x| + cost (l.map Term.factors) G J x)
    rw [abs_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (H.trans (le_add_of_nonneg_right hc)) (abs_nonneg _))
      ((hc' G J x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb)
        (cost_nonneg _ _ _ _)))

def Majorized (A : ℝ) (d : ℕ) (S : Set Expression) : Prop :=
  ∃ (L : Terms) (B : ℝ), 0 ≤ B ∧ Valid d L ∧ ∀ u ∈ S, ∀ {O G J x},
    Data O G J → x ∈ O → Box G x A → |u G J x| ≤ B * cost L G J x

theorem majorized {d : ℕ} {S : Set Expression} (hs : S.Finite) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ u ∈ S, HasExpansion d 2 u) : Majorized A d S := by
  classical
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨[],0,le_rfl,by simp [Valid],by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨K,b,hb,hK,hb'⟩ := ih (fun u h => hu _ (mem_insert_of_mem _ h))
    obtain ⟨l,hl,he⟩ := hu a (mem_insert _ _)
    obtain ⟨c,hc,hc'⟩ := total_bound l hA
    have hv : Valid d (l.map Term.factors) := by
      intro m hm
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      exact hl t ht
    refine ⟨K ++ l.map Term.factors,b+c,by positivity,hK.append hv,?_⟩
    intro u h O G J x hD hx hB
    rw [cost_append,mul_add]
    rcases h with rfl|h
    · rw [he hD hx]
      exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (cost_nonneg _ _ _ _))
        ((hc' G J x hB).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hb) (cost_nonneg _ _ _ _)))
    · exact le_add_of_le_of_nonneg ((hb' u h hD hx hB).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hc) (cost_nonneg _ _ _ _)))
        (mul_nonneg (by positivity) (cost_nonneg _ _ _ _))

def errorSet (n : ℕ) : Set Expression :=
  (⋃ i, ⋃ j, ⋃ k, range fun σ : Fin (n-2) → Index => metricError i j k (List.ofFn σ)) ∪
  (⋃ j, ⋃ k, range fun σ : Fin n → Index => secondError j k (List.ofFn σ))

theorem error_majorized {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    Majorized A (n+1) (errorSet n) := by
  apply majorized _ hA
  · intro u hu
    rcases hu with hu|hu
    · obtain ⟨i,j,k,σ,rfl⟩ := by simpa only [mem_iUnion,mem_range] using hu
      have hh := metric_error i j k (List.ofFn σ)
      rw [List.length_ofFn,show n-2+3 = n+1 by omega] at hh
      exact hh
    · obtain ⟨j,k,σ,rfl⟩ := by simpa only [mem_iUnion,mem_range] using hu
      simpa only [List.length_ofFn] using second_error j k (List.ofFn σ)
  · exact (finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun k =>
      finite_range _).union (finite_iUnion fun j => finite_iUnion fun k => finite_range _)

theorem metric_mem {n : ℕ} (i j k : Index) {I : Word} (hI : I.length+2 = n) :
    metricError i j k I ∈ errorSet n := by
  left
  refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨k,?_⟩⟩⟩
  rw [show n-2 = I.length by omega]
  exact ⟨I.get,by simp only [List.ofFn_get]⟩

theorem second_mem {n : ℕ} (j k : Index) {I : Word} (hI : I.length = n) :
    secondError j k I ∈ errorSet n := by
  right
  refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨k,?_⟩⟩
  rw [← hI]
  exact ⟨I.get,by simp only [List.ofFn_get]⟩

end Curvature.Harmonic.ExteriorChart.Orders
