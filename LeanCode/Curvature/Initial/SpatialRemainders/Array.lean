import Curvature.Initial.SpatialRemainders.Setting

/-!
# Ordered array norms for spatial remainders

Lemma 72.20, `st:fd096-2:spatial-remainders`. The simultaneous
derivative of a real array is a two-row Euclidean array of the same
entries. The drift is retained when projecting the operator.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.SpatialRemainders
open Parabolic.Interior (Event D dt D_smooth)
open Parabolic.Interior.Mixed (jet smooth post row spatial first_eq second_eq Indices Values)
open Parabolic.Interior
open Parabolic.Graph (Plane)
open Sobolev (axis)

theorem project {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Event} {x : Event} {u : Event → E} {v : Scalar}
    (A : Mixed.MatrixField) (V : Event → Plane) (T : E →L[ℝ] ℝ)
    (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (he : EqOn (T ∘ u) v Ω) (hx : x ∈ Ω) :
    T (Parabolic.Interior.L A V u x) = Parabolic.Interior.L A V v x := by
  have hh (l : Mixed.Word) : T (jet l u x) = jet l v x :=
    (post T ho hu l hx).symm.trans (Mixed.congr ho he l hx)
  have ht : T (dt u x) = dt v x := hh [none]
  have hs (i j) : T (D (D u) x i j) = D (D v) x i j := by
    rw [second_eq ho hu hx,second_eq ho hv hx,hh]
  have hd (i) : T (D u x i) = D v x i := by
    rw [first_eq ho hu hx,first_eq ho hv hx,hh]
  simp only [Parabolic.Interior.L,map_sub,map_sum,map_smul,ht,hs,hd]

namespace Graph
variable (p : Graph) {x : Event} {n : ℕ}

def array (n : ℕ) (x : Event) : Values n :=
  WithLp.toLp 2 fun a => jet (row a) p.r x

theorem array_smooth (n : ℕ) : ContDiffOn ℝ ∞ (p.array n) p.Ω :=
  (contDiffOn_piLp 2).mpr fun _ => Mixed.smooth p.opened p.smooth _

theorem entry_bound (x : Event) (l : Word) : |J l p.r x| ≤ ‖p.array l.length x‖ := by
  have h := PiLp.norm_apply_le (p.array l.length x) l.get
  simpa only [array,PiLp.toLp_apply,row,List.ofFn_get,Real.norm_eq_abs] using h

theorem D_entry (hx : x ∈ p.Ω) (i : Fin 2) (a : Indices n) :
    D (p.array n) x i a = jet (some i :: row a) p.r x := by
  rw [first_eq p.opened (p.array_smooth n) hx]
  exact (post (EuclideanSpace.proj (𝕜 := ℝ) a) p.opened (p.array_smooth n) [some i] hx).symm

theorem DD_entry (hx : x ∈ p.Ω) (i j : Fin 2) (a : Indices n) :
    D (D (p.array n)) x i j a = jet (some i :: some j :: row a) p.r x := by
  rw [second_eq p.opened (p.array_smooth n) hx]
  exact (post (EuclideanSpace.proj (𝕜 := ℝ) a) p.opened (p.array_smooth n) [some i,some j] hx).symm

theorem array_succ (n : ℕ) (hx : x ∈ p.Ω) :
    ‖p.array (n+1) x‖ = ‖D (p.array n) x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [p.D_entry hx]
  change ‖jet (row (Fin.cons i a)) p.r x‖^2 = _
  rw [row,List.ofFn_succ]
  simp only [Fin.cons_zero]
  rfl

theorem D_succ (n : ℕ) (hx : x ∈ p.Ω) :
    ‖D (p.array (n+1)) x‖ = ‖D (D (p.array n)) x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [p.D_entry hx,p.DD_entry hx]
  change ‖jet (some i :: row (Fin.cons j a)) p.r x‖^2 = _
  rw [row,List.ofFn_succ]
  simp only [Fin.cons_zero]
  rfl

theorem L_entry (A : Mixed.MatrixField) (V : Event → Plane) (hx : x ∈ p.Ω) (a : Indices n) :
    Parabolic.Interior.L A V (p.array n) x a =
      Parabolic.Interior.L A V (J (List.ofFn a) p.r) x :=
  project A V (EuclideanSpace.proj a) p.opened (p.array_smooth n)
    (Mixed.smooth p.opened p.smooth _) (fun _ _ => rfl) hx

theorem LD_entry (A : Mixed.MatrixField) (V : Event → Plane) (hx : x ∈ p.Ω)
    (i : Fin 2) (a : Indices n) :
    Parabolic.Interior.L A V (D (p.array n)) x i a =
      Parabolic.Interior.L A V (J (i::List.ofFn a) p.r) x :=
  project A V ((EuclideanSpace.proj (𝕜 := ℝ) a).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => Values n) i)) p.opened
    (D_smooth p.opened (p.array_smooth n))
    (Mixed.smooth p.opened p.smooth _) (fun _ hy => p.D_entry hy i a) hx

end Graph
end Curvature.Initial.SpatialRemainders
