import Curvature.Parabolic.Interior.Mixed.Equation

/-!
# The full array used in the interior step

Lemma `st:fd023-1:local-mixed`. The simultaneous spatial derivative
of order m contains all ordered words with repetitions. Projections
of its gradient and Hessian recover every word of order m+1 and m+2.
The scalar nondivergence operator commutes with the fixed projections.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed
open Graph (Plane)
open Sobolev (Gradient axis)

abbrev Indices (m : ℕ) := Fin m → Fin 2
abbrev Values (m : ℕ) := EuclideanSpace ℝ (Indices m)
def count (m : ℕ) := (Fintype.card (Indices m) : ℝ)
def row {m : ℕ} (a : Indices m) := spatial (List.ofFn a)

@[simp] theorem row_length {m : ℕ} (a : Indices m) : (row a).length = m := by simp [row]
@[simp] theorem row_clocks {m : ℕ} (a : Indices m) : clocks (row a) = 0 := clocks_spatial _
theorem count_nonneg (m : ℕ) : 0 ≤ count m := Nat.cast_nonneg _

theorem norm_le {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (v : PiLp 2 E) {B : ℝ} (h : ∀ i, ‖v i‖ ≤ B) :
    ‖v‖ ≤ (Fintype.card ι : ℝ)*B := by
  refine le_trans (b := ∑ i, ‖v i‖) ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => B) fun i _ => h i).trans_eq
      (by simp)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Event} {x : Event} {P : Event → E}

theorem post (T : E →L[ℝ] F) (ho : IsOpen Ω) (hp : ContDiffOn ℝ ∞ P Ω) (l : Word) :
    EqOn (jet l (T ∘ P)) (T ∘ jet l P) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    change fderiv ℝ (jet l _) x (direction i) = _
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq]
    exact DFunLike.congr_fun (T.hasFDerivAt.comp x (diff ho hp l hx).hasFDerivAt).fderiv _

theorem L_project (A : MatrixField) (T : E →L[ℝ] ℝ) (ho : IsOpen Ω)
    (hp : ContDiffOn ℝ ∞ P Ω) {u : Event → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (he : EqOn (T ∘ P) u Ω) (hx : x ∈ Ω) :
    T (L A 0 P x) = L A 0 u x := by
  have hh (l : Word) : T (jet l P x) = jet l u x :=
    (post T ho hp l hx).symm.trans (congr ho he l hx)
  have ht : T (dt P x) = dt u x := hh [none]
  have hs (i j) : T (D (D P) x i j) = D (D u) x i j := by
    rw [second_eq ho hp hx,second_eq ho hu hx,hh]
  simp only [L,Pi.zero_apply,PiLp.zero_apply,zero_smul,Finset.sum_const_zero,sub_zero,
    map_sub,map_sum,map_smul,ht,hs]

namespace Problem
variable {R M B : ℝ} {n m : ℕ} (p : Problem R M B n)

def array (m : ℕ) (x : Event) : Values m :=
  WithLp.toLp 2 fun a => jet (row a) p.u x

theorem array_smooth (m : ℕ) : ContDiffOn ℝ ∞ (p.array m) p.Ω :=
  (contDiffOn_piLp 2).mpr fun _ => smooth p.opened p.state _

theorem D_entry (hx : x ∈ p.Ω) (i : Fin 2) (a : Indices m) :
    D (p.array m) x i a = jet (some i :: row a) p.u x := by
  let T := EuclideanSpace.proj (𝕜 := ℝ) a
  rw [first_eq p.opened (p.array_smooth m) hx]
  exact (post T p.opened (p.array_smooth m) [some i] hx).symm

theorem DD_entry (hx : x ∈ p.Ω) (i j : Fin 2) (a : Indices m) :
    D (D (p.array m)) x i j a = jet (some i :: some j :: row a) p.u x := by
  let T := EuclideanSpace.proj (𝕜 := ℝ) a
  rw [second_eq p.opened (p.array_smooth m) hx]
  exact (post T p.opened (p.array_smooth m) [some i,some j] hx).symm

theorem L_entry (hx : x ∈ p.Ω) (a : Indices m) :
    L p.A 0 (p.array m) x a = L p.A 0 (jet (row a) p.u) x :=
  L_project p.A (EuclideanSpace.proj a) p.opened (p.array_smooth m)
    (smooth p.opened p.state _) (fun _ _ => rfl) hx

theorem LD_entry (hx : x ∈ p.Ω) (i : Fin 2) (a : Indices m) :
    L p.A 0 (D (p.array m)) x i a = L p.A 0 (jet (some i :: row a) p.u) x := by
  let T := (EuclideanSpace.proj (𝕜 := ℝ) a).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => Values m) i)
  exact L_project p.A T p.opened (D_smooth p.opened (p.array_smooth m))
    (smooth p.opened p.state _) (fun _ hy => p.D_entry hy i a) hx

theorem entry_one (hx : x ∈ p.Ω) (k : List (Fin 2)) (hk : k.length = m+1) :
    |jet (spatial k) p.u x| ≤ ‖D (p.array m) x‖ := by
  cases k with
  | nil => simp at hk
  | cons i k =>
    have he : k.length = m := by simpa using hk
    subst m
    have hh := p.D_entry hx i k.get
    rw [row,List.ofFn_get] at hh
    change ‖jet (some i :: spatial k) p.u x‖ ≤ _
    rw [← hh]
    exact (PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)

theorem entry_two (hx : x ∈ p.Ω) (k : List (Fin 2)) (hk : k.length = m+2) :
    |jet (spatial k) p.u x| ≤ ‖D (D (p.array m)) x‖ := by
  rcases k with _|⟨i,_|⟨j,k⟩⟩
  · simp at hk
  · simp at hk
  have he : k.length = m := by simp at hk; omega
  subst m
  have hh := p.DD_entry hx i j k.get
  rw [row,List.ofFn_get] at hh
  change ‖jet (some i :: some j :: spatial k) p.u x‖ ≤ _
  rw [← hh]
  exact (PiLp.norm_apply_le _ _).trans
    ((PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _))

end Problem
end Curvature.Parabolic.Interior.Mixed
