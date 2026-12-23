import Curvature.Connection.Classes.Setting
import Mathlib.Data.ENNReal.Real

/-!
# Classes of the curl source

Definition `st:massless-baseline:curl-classes`. The two tables are lists of rows. A slot of a
row holds a family of scalar generators together with its time and space exponents. A member of
a row is a product with one generator from each slot, and a table with constant `K` consists of
the sums of at most `⌊K⌋` such products with real coefficients of modulus at most `K`. The
exponents of the space norms add up to `1/2` in the divergence table and to `5/6` in the other
table, and each row has at most one slot with time exponent two.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise ENNReal
noncomputable section

namespace Curvature.Recovery

open Connection (Family Setting)
open Connection.Family

/-- Sums of at most `N` members of `S` with real coefficients of modulus at most `b`. -/
def lists {M : Type*} (S : Set (M → ℝ)) (N : ℕ) (b : ℝ) : Set (M → ℝ) :=
  {f | ∃ (q : ℕ) (c : Fin q → ℝ) (u : Fin q → M → ℝ), q ≤ N ∧ (∀ h, |c h| ≤ b) ∧
    (∀ h, u h ∈ S) ∧ f = ∑ h, c h • u h}

theorem lists_zero {M : Type*} (S : Set (M → ℝ)) (N : ℕ) (b : ℝ) : 0 ∈ lists S N b :=
  ⟨0,Fin.elim0,Fin.elim0,Nat.zero_le N,fun h => h.elim0,fun h => h.elim0,by simp⟩

theorem lists_mono {M : Type*} {S S' : Set (M → ℝ)} {N N' : ℕ} {b b' : ℝ} (hS : S ⊆ S')
    (hN : N ≤ N') (hb : b ≤ b') : lists S N b ⊆ lists S' N' b' :=
  fun _ ⟨q,c,u,hq,hc,hu,hf⟩ => ⟨q,c,u,hq.trans hN,fun h => (hc h).trans hb,fun h => hS (hu h),hf⟩

namespace CurlClasses

/-- One factor of a product class, with its exponents in time and in space. -/
structure Slot where
  family : Family
  time : ℝ≥0∞
  space : ℝ≥0∞

/-- The rows of the divergence table `𝔇`. -/
def divergenceRows : List (List Slot) := [
  [⟨time,2,⊤⟩, ⟨space.T,⊤,2⟩],
  [⟨time,2,⊤⟩, ⟨time.d,⊤,2⟩],
  [⟨space,⊤,6⟩, ⟨time.d,⊤,3⟩],
  [⟨space + accel,⊤,21/4⟩, ⟨time.T,2,42/13⟩],
  [⟨time,⊤,6⟩, ⟨accel.T,⊤,3⟩],
  [⟨conn,⊤,6⟩, ⟨conn,⊤,6⟩, ⟨conn,⊤,6⟩],
  [⟨accel,⊤,⊤⟩, ⟨curv,⊤,2⟩]]

/-- The rows of the non-divergence table `𝔑`. -/
def sourceRows : List (List Slot) := [
  [⟨time.d,⊤,3⟩, ⟨space.T + time.d,⊤,2⟩],
  [⟨accel.T,⊤,3⟩, ⟨space.T,⊤,2⟩],
  [⟨space,⊤,6⟩, ⟨time.d.d,⊤,3/2⟩],
  [⟨space + accel,⊤,21/4⟩, ⟨time.T.d,2,14/9⟩],
  [⟨conn,⊤,6⟩, ⟨conn,⊤,6⟩, ⟨curv + space.T + space.d + time.d,⊤,2⟩],
  [⟨space + accel,⊤,14/5⟩, ⟨conn,⊤,6⟩, ⟨time.T,2,42/13⟩],
  [⟨accel.d,⊤,3⟩, ⟨curv,⊤,2⟩]]

/-- The union of the product families of the divergence table. -/
def divergence : Family :=
  time * space.T + time * time.d + space * time.d + (space + accel) * time.T + time * accel.T +
    conn * conn * conn + accel * curv

/-- The union of the product families of the non-divergence table. -/
def source : Family :=
  time.d * (space.T + time.d) + accel.T * space.T + space * time.d.d +
    (space + accel) * time.T.d + conn * conn * (curv + space.T + space.d + time.d) +
    (space + accel) * conn * time.T + accel.d * curv

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The products with one scalar member from each slot of a row. -/
def row (r : List Slot) : Set (M → ℝ) := (r.map fun s => C.family s.family).prod

/-- The product families of the rows and the families of the two tables agree. -/
theorem family_rows :
    C.family divergence = {f | ∃ r ∈ divergenceRows, f ∈ row C r} ∧
    C.family source = {f | ∃ r ∈ sourceRows, f ∈ row C r} := by
  constructor <;> ext f
  · simp only [divergence,divergenceRows,row,C.family_union,C.family_prod,mem_union,mem_setOf_eq,
      List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,or_assoc]
  · simp only [source,sourceRows,row,C.family_union,C.family_prod,mem_union,mem_setOf_eq,
      List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,or_assoc]

/-- **Definition** `st:massless-baseline:curl-classes`. The function `f` belongs to the table
with product families `S` and constant `K`. An empty sum is allowed. -/
def Table (S : Family) (K : ℝ) (f : M → ℝ) : Prop := f ∈ lists (C.family S) ⌊K⌋₊ K

variable {C} {S : Family} {K K' : ℝ} {f : M → ℝ}

theorem Table.zero : Table C S K 0 := lists_zero _ _ _

theorem Table.mono (h : Table C S K f) (hK : K ≤ K') : Table C S K' f :=
  lists_mono subset_rfl (Nat.floor_mono hK) hK h

theorem Table.mem_cls (h : Table C S K f) : f ∈ C.cls ℝ S := by
  obtain ⟨q,c,u,-,-,hu,rfl⟩ := h
  exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span (hu h))

theorem Table.smooth (h : Table C S K f) : SmoothScalar I f :=
  Setting.smooth_real (C.isFamily S) h.mem_cls

variable (C) in
/-- A source `∑ e_j G_j + H`. The derivative acts on the whole function `G_j`, which is a sum
from the divergence table, and `H` belongs to the non-divergence table. -/
def Source (K : ℝ) (f : M → ℝ) : Prop :=
  ∃ (G : Fin 3 → M → ℝ) (h : M → ℝ), (∀ j, Table C divergence K (G j)) ∧ Table C source K h ∧
    f = fun p => ∑ j, C.d (G j) p j + h p

end Setting

/-! ### Exponents -/

private theorem inv_ratio {x : ℝ≥0∞} (a b : ℕ) (ha : a ≠ 0) (h : (a:ℝ≥0∞)/b = x) :
    x⁻¹ = ENNReal.ofReal ((b:ℝ)/a) := by
  rw [← h,ENNReal.inv_div (.inl (ENNReal.natCast_ne_top b)) (.inr (Nat.cast_ne_zero.mpr ha)),
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)),ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

/-- The reciprocal space exponents of each row have sum `1/2` and `5/6`, respectively. -/
theorem space_exponents :
    (∀ r ∈ divergenceRows, (r.map fun s => s.space⁻¹).sum = (2:ℝ≥0∞)⁻¹) ∧
    ∀ r ∈ sourceRows, (r.map fun s => s.space⁻¹).sum = (6/5:ℝ≥0∞)⁻¹ := by
  have h₂ := inv_ratio (x := 2) 2 1 two_ne_zero (by simp)
  have h₃ := inv_ratio (x := 3) 3 1 three_ne_zero (by simp)
  have h₆ := inv_ratio (x := 6) 6 1 (by norm_num) (by simp)
  have h₃₂ := inv_ratio (x := 3/2) 3 2 three_ne_zero (by simp)
  have h₆₅ := inv_ratio (x := 6/5) 6 5 (by norm_num) (by simp)
  have h₂₁ := inv_ratio (x := 21/4) 21 4 (by norm_num) (by simp)
  have h₄₂ := inv_ratio (x := 42/13) 42 13 (by norm_num) (by simp)
  have h₁₄ := inv_ratio (x := 14/9) 14 9 (by norm_num) (by simp)
  have h₁₅ := inv_ratio (x := 14/5) 14 5 (by norm_num) (by simp)
  constructor
  all_goals
    simp only [divergenceRows,sourceRows,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      ENNReal.inv_top,zero_add,h₂,h₃,h₆,h₃₂,h₆₅,h₂₁,h₄₂,h₁₄,h₁₅]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num

/-- In each row all time exponents are `2` or `∞`, and at most one of them is `2`. -/
theorem time_exponents : ∀ r ∈ divergenceRows ++ sourceRows,
    (∀ s ∈ r, s.time = 2 ∨ s.time = ⊤) ∧ r.Pairwise fun s s' => s.time = ⊤ ∨ s'.time = ⊤ := by
  simp [divergenceRows,sourceRows]

end CurlClasses

end Curvature.Recovery
