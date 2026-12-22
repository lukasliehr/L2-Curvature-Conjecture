import Curvature.Connection.Classes.TemporalCount
import Curvature.Connection.Classes.Uniform

/-!
# The class and the pointwise bound for the temporal connection

Proposition `st:connection:A0`(c). The sixteen signed lists come from the
universal vacuum Coulomb frame, so they do not depend on the setting. Every
factor is zero or a signed lowered entry with first index below the second.
The triangle inequality over a list of length at most 810 gives the bound.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

universe u v w

open Family FrameAlgebra

/-- Squared Euclidean length over the independent lowered pairs of a matrix. -/
def pairSq (U : Mat) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x : Fin 4 × Fin 4 => x.1 < x.2, lower U x.1 x.2 ^ 2

theorem pairSq_nonneg (U : Mat) : 0 ≤ pairSq U := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lower_sq (U : Mat) (i j : Fin 4) : lower U i j ^ 2 = U i j ^ 2 := by
  rw [lower, Matrix.of_apply, mul_pow, sq (sign i), sign_mul, one_mul]

/-- Every mixed entry is zero or a signed independent lowered entry. -/
theorem entry_sq_le {U : Mat} (h : ∀ i j, lower U i j = -lower U j i) (i j : Fin 4) :
    U i j ^ 2 ≤ pairSq U := by
  have hs {i j : Fin 4} (hij : i < j) : lower U i j ^ 2 ≤ pairSq U :=
    Finset.single_le_sum (f := fun x : Fin 4 × Fin 4 => lower U x.1 x.2 ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  rw [← lower_sq]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hs hij
  · have h0 : lower U i i = 0 := by linarith [h i i]
    rw [h0, zero_pow two_ne_zero]
    exact pairSq_nonneg U
  · rw [h, neg_sq]
    exact hs hij

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {S : Family}

/-- The sum of the signed values in a list. -/
def signed (L : SignedList S) (p : M) : ℝ := (L.map fun x => ((x.1 : ℤ) : ℝ) * C.value S x.2 p).sum

theorem ev_signed (L : SignedList S) (p : M) : ev I p (C.algebra.signed L) = C.signed L p := by
  rw [FrameAlgebra.signed, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    rw [Function.comp_apply, map_mul, map_intCast]
    rfl)

/-- A common bound of the generators bounds a signed list by its length. -/
theorem abs_signed_le (L : SignedList S) (p : M) {b : ℝ} (hb : ∀ h, |C.value S h p| ≤ b) :
    |C.signed L p| ≤ L.length * b := by
  induction L with
  | nil => simp [signed]
  | cons x L ih =>
    have hx : |((x.1 : ℤ) : ℝ) * C.value S x.2 p| ≤ b := by
      rw [abs_mul]
      rcases Int.units_eq_one_or x.1 with h | h <;> rw [h] <;> simpa using hb x.2
    change |((x.1 : ℤ) : ℝ) * C.value S x.2 p + C.signed L p| ≤ _
    rw [List.length_cons, Nat.cast_succ, add_one_mul]
    linarith [abs_add_le (((x.1 : ℤ) : ℝ) * C.value S x.2 p) (C.signed L p)]

/-! ### Lengths over the independent lowered pairs -/

/-- The length of the spatial connection and the acceleration. -/
def potLength (p : M) : ℝ := √(∑ i : Fin 3, pairSq (C.A i.succ p) + ∑ i, C.a i p ^ 2)

/-- The length of the arrays `dA`, `TA` and `dA₀`. -/
def derLength (p : M) : ℝ := √(
  ∑ l : Fin 3, ∑ i : Fin 3, pairSq (matrix (D I (C.e l.succ)) (C.A i.succ) p) +
  ∑ i : Fin 3, pairSq (matrix C.T (C.A i.succ) p) +
  ∑ l : Fin 3, pairSq (matrix (D I (C.e l.succ)) (C.A 0) p))

/-- The length of the full connection. -/
def connLength (p : M) : ℝ := √(∑ i : Fin 3, pairSq (C.A i.succ p) + pairSq (C.A 0 p))

variable {C} {p : M}

theorem lower_A (μ i j : Fin 4) : lower (C.A μ p) i j = -lower (C.A μ p) j i := by
  have h := congrArg (ev I p) (C.algebra.lower_skew μ i j)
  rw [map_neg, map_smul, map_smul] at h
  exact h

theorem lower_D (μ ν i j : Fin 4) : lower (matrix (D I (C.e μ)) (C.A ν) p) i j =
    -lower (matrix (D I (C.e μ)) (C.A ν) p) j i := by
  have h : ev I p (C.algebra.D μ (sign i • C.algebra.A ν i j)) =
      ev I p (C.algebra.D μ (-(sign j • C.algebra.A ν j i))) :=
    congrArg (fun x => ev I p (C.algebra.D μ x)) (C.algebra.lower_skew ν i j)
  rw [map_neg, map_neg, Derivation.map_smul, Derivation.map_smul, map_smul, map_smul] at h
  exact h

theorem single_le₃ {f : Fin 3 → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Fin 3) : f i ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)

theorem pot_le (h : pot.Index) : |C.value pot h p| ≤ C.potLength p := by
  have h₁ : 0 ≤ ∑ i : Fin 3, pairSq (C.A i.succ p) := Finset.sum_nonneg fun _ _ => pairSq_nonneg _
  have h₂ : 0 ≤ ∑ i, C.a i p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.abs_le_sqrt ?_
  rcases h with ⟨i, u, v⟩ | i
  · exact ((entry_sq_le (lower_A i.succ) u v).trans
      (single_le₃ (fun i => pairSq_nonneg (C.A i.succ p)) i)).trans (le_add_of_nonneg_right h₂)
  · have he : C.value pot (.inr i) p = C.a i p := C.ev_a p i
    rw [he]
    exact (single_le₃ (fun i => sq_nonneg (C.a i p)) i).trans (le_add_of_nonneg_left h₁)

theorem conn_le (h : conn.Index) : |C.value conn h p| ≤ C.connLength p := by
  have h₁ : 0 ≤ ∑ i : Fin 3, pairSq (C.A i.succ p) := Finset.sum_nonneg fun _ _ => pairSq_nonneg _
  refine Real.abs_le_sqrt ?_
  rcases h with ⟨i, u, v⟩ | ⟨u, v⟩
  · exact ((entry_sq_le (lower_A i.succ) u v).trans
      (single_le₃ (fun i => pairSq_nonneg (C.A i.succ p)) i)).trans
      (le_add_of_nonneg_right (pairSq_nonneg _))
  · exact (entry_sq_le (lower_A 0) u v).trans (le_add_of_nonneg_left h₁)

theorem der_le (h : der.Index) : |C.value der h p| ≤ C.derLength p := by
  have h₁ : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, pairSq (matrix (D I (C.e l.succ)) (C.A i.succ) p) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pairSq_nonneg _
  have h₂ : 0 ≤ ∑ i : Fin 3, pairSq (matrix C.T (C.A i.succ) p) :=
    Finset.sum_nonneg fun _ _ => pairSq_nonneg _
  have h₃ : 0 ≤ ∑ l : Fin 3, pairSq (matrix (D I (C.e l.succ)) (C.A 0) p) :=
    Finset.sum_nonneg fun _ _ => pairSq_nonneg _
  refine Real.abs_le_sqrt ?_
  rcases h with (⟨l, i, u, v⟩ | ⟨i, u, v⟩) | ⟨l, u, v⟩
  · have h := (entry_sq_le (lower_D (C := C) (p := p) l.succ i.succ) u v).trans
      ((single_le₃ (fun i => pairSq_nonneg (matrix (D I (C.e l.succ)) (C.A i.succ) p)) i).trans
        (single_le₃ (f := fun l : Fin 3 =>
            ∑ i : Fin 3, pairSq (matrix (D I (C.e l.succ)) (C.A i.succ) p))
          (fun l => Finset.sum_nonneg fun _ _ => pairSq_nonneg _) l))
    exact h.trans (by linarith)
  · have h := (entry_sq_le (lower_D (C := C) (p := p) 0 i.succ) u v).trans
      (single_le₃ (fun i => pairSq_nonneg (matrix C.T (C.A i.succ) p)) i)
    exact h.trans (by linarith)
  · have h := (entry_sq_le (lower_D (C := C) (p := p) l.succ 0) u v).trans
      (single_le₃ (fun l : Fin 3 => pairSq_nonneg (matrix (D I (C.e l.succ)) (C.A 0) p)) l)
    exact h.trans (by linarith)

/-- Every generator is bounded by the products of lengths in the statement. -/
theorem temporal_generator_le (h : temporalFamily.Index) : |C.value temporalFamily h p| ≤
    C.potLength p * (C.derLength p + C.potLength p * C.connLength p) := by
  have hP : 0 ≤ C.potLength p := Real.sqrt_nonneg _
  have hD : 0 ≤ C.derLength p := Real.sqrt_nonneg _
  have hZ : 0 ≤ C.connLength p := Real.sqrt_nonneg _
  have hm {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)
  rcases h with ⟨i, j⟩ | ⟨⟨i, j⟩, k⟩
  · refine (hm (pot_le (C := C) (p := p) i) (der_le (C := C) (p := p) j)).trans ?_
    nlinarith [mul_nonneg hP (mul_nonneg hP hZ)]
  · refine (hm (hm (pot_le (C := C) (p := p) i) (pot_le (C := C) (p := p) j))
      (conn_le (C := C) (p := p) k)).trans ?_
    nlinarith [mul_nonneg hP hD]

/-- A matrix of signed lists with at most 810 products per entry obeys the
length bound. -/
theorem length_bound {U : Mat} {L : Fin 4 → Fin 4 → SignedList temporalFamily}
    (hL : ∀ α β, (L α β).length ≤ 810) (hU : ∀ α β, U α β = C.signed (L α β) p) : √(pairSq U) ≤
      12960 * C.potLength p * (C.derLength p + C.potLength p * C.connLength p) := by
  set X := C.potLength p * (C.derLength p + C.potLength p * C.connLength p) with hX
  have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have he (α β : Fin 4) : U α β ^ 2 ≤ (810 * X) ^ 2 := by
    rw [hU]
    refine sq_le_sq' ?_ ?_
    all_goals
      have h := C.abs_signed_le (L α β) p temporal_generator_le
      have hl : ((L α β).length : ℝ) * X ≤ 810 * X :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hL α β) hX0
      have h' := abs_le.mp (h.trans hl)
      linarith [h'.1, h'.2]
  have hs : pairSq U ≤ 6 * (810 * X) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => by rw [lower_sq]; exact he x.1 x.2).trans ?_
    have hc : (Finset.univ.filter fun x : Fin 4 × Fin 4 => x.1 < x.2).card = 6 := by decide
    rw [hc, nsmul_eq_mul]
    norm_num
  rw [mul_assoc, ← hX]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hs.trans ?_⟩
  nlinarith [sq_nonneg X]

end Setting

/-- The cubic products of the count belong to the class in the statement. -/
theorem temporalFamily_le {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B) :
    E.cls ℝ temporalFamily ≤ E.cls ℝ (pot * der + pot * (conn * conn)) := by
  refine add_le (fun x hx => mem_left hx) (mul_le fun x hx y hy => ?_)
  rw [mul_comm]
  refine mul_mem_of (x := y) (mul_le fun a ha b hb => ?_) hx
  change y * (a * b) ∈ E.cls ℝ (pot * der + pot * (conn * conn))
  rw [show y * (a * b) = a * (b * y) by ring]
  exact mem_right (mem_mul ha (mem_mul (Submodule.span_mono E.pot_conn hb) hy))

/-- Signed lists for the temporal connection, fixed before the setting. -/
theorem temporal_connection : ∃ L : Fin 4 → Fin 4 → SignedList temporalFamily,
    (∀ α β, (L α β).length ≤ 810) ∧
    ∑ α, ∑ β, ((L α β).map fun x => |((x.1 : ℤ) : ℝ)|).sum ≤ 16 * 810 ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t), C.metric.Vacuum → C.Coulomb →
      (∀ α β p, C.lap (fun q => C.A 0 q α β) p = C.signed (L α β) p) ∧
      (∀ α β, C.lap (fun q => C.A 0 q α β) ∈
        C.cls ℝ (pot * (space.d + space.T + time.d) + pot * (conn * conn))) ∧
      ∀ p, √(pairSq (matrix C.lap (C.A 0) p)) ≤
        12960 * C.potLength p * (C.derLength p + C.potLength p * C.connLength p) := by
  choose L hL he using
    temporal_count (E := universal.{u}) universal_vacuum universal_coulomb
  refine ⟨L, hL, ?_, ?_⟩
  · have h1 (α β : Fin 4) : ((L α β).map fun x => |((x.1 : ℤ) : ℝ)|).sum ≤ 810 := by
      have h : ((L α β).map fun x => |((x.1 : ℤ) : ℝ)|) = (L α β).map fun _ => (1 : ℝ) :=
        List.map_congr_left fun x _ => by
          rcases Int.units_eq_one_or x.1 with h | h <;> rw [h] <;> simp
      rw [h, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
      exact_mod_cast hL α β
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => h1 α β).trans ?_
    norm_num
  · intro E H M _ _ _ _ _ _ I _ g t C hv hc
    have h (α β : Fin 4) : C.algebra.lap (C.algebra.A 0 α β) = C.algebra.signed (L α β) := by
      have h := congrArg (C.model hv hc).proj.map (he α β)
      rw [Hom.signed, Hom.lap, Hom.A] at h
      exact h.symm
    have hp (α β : Fin 4) (p : M) : C.lap (fun q => C.A 0 q α β) p = C.signed (L α β) p := by
      rw [← C.ev_signed, ← h]
      exact (C.ev_lap (p := p) (C.algebra.A 0 α β)).symm
    refine ⟨hp, fun α β => ?_, fun p => Setting.length_bound hL fun α β => hp α β p⟩
    have hm := C.cls_real (temporalFamily_le _ (C.algebra.signed_mem (L α β)))
    rw [← h] at hm
    convert hm using 1
    exact funext fun p => (C.ev_lap (p := p) (C.algebra.A 0 α β)).symm

end Curvature.Connection
