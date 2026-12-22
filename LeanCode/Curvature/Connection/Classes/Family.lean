import Curvature.Connection.Equations.CurrentAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Algebra.Operations

/-!
# Tagged families of connection components

Definitions `st:connection:classes` and `st:fd040-1:sources`. A family is a
formal expression in the primitive component families. Its finite index type
does not depend on the frame and records every component index, direction and
union tag. Evaluation turns an index into an element of the frame algebra.
Coefficients are Laurent polynomials in the lapse or real constants.
-/

open scoped LaurentPolynomial Pointwise
noncomputable section

namespace Curvature.Connection

/-- Formal families built from the component families. -/
inductive Family
  | space | time | accel | curv | lapse
  | union (S S' : Family) | prod (S S' : Family) | d (S : Family) | T (S : Family)

namespace Family

/-- Component indices of a family. Unions use disjoint sums, products use
pairs, a spatial derivative attaches its direction and the normal derivative
keeps the index. -/
def Index : Family → Type
  | space => Fin 3 × Fin 4 × Fin 4
  | time => Fin 4 × Fin 4
  | accel => Fin 3
  | curv => Fin 4 × Fin 4 × Fin 4 × Fin 4
  | lapse => Fin 3
  | union S S' => S.Index ⊕ S'.Index
  | prod S S' => S.Index × S'.Index
  | d S => Fin 3 × S.Index
  | T S => S.Index

instance fintype : (S : Family) → Fintype S.Index
  | space => inferInstanceAs (Fintype (Fin 3 × Fin 4 × Fin 4))
  | time => inferInstanceAs (Fintype (Fin 4 × Fin 4))
  | accel => inferInstanceAs (Fintype (Fin 3))
  | curv => inferInstanceAs (Fintype (Fin 4 × Fin 4 × Fin 4 × Fin 4))
  | lapse => inferInstanceAs (Fintype (Fin 3))
  | union S S' => letI := fintype S; letI := fintype S'; inferInstanceAs (Fintype (_ ⊕ _))
  | prod S S' => letI := fintype S; letI := fintype S'; inferInstanceAs (Fintype (_ × _))
  | d S => letI := fintype S; inferInstanceAs (Fintype (Fin 3 × _))
  | T S => fintype S

instance decidableEq : (S : Family) → DecidableEq S.Index
  | space => inferInstanceAs (DecidableEq (Fin 3 × Fin 4 × Fin 4))
  | time => inferInstanceAs (DecidableEq (Fin 4 × Fin 4))
  | accel => inferInstanceAs (DecidableEq (Fin 3))
  | curv => inferInstanceAs (DecidableEq (Fin 4 × Fin 4 × Fin 4 × Fin 4))
  | lapse => inferInstanceAs (DecidableEq (Fin 3))
  | union S S' => letI := decidableEq S; letI := decidableEq S'
                  inferInstanceAs (DecidableEq (_ ⊕ _))
  | prod S S' => letI := decidableEq S; letI := decidableEq S'
                 inferInstanceAs (DecidableEq (_ × _))
  | d S => letI := decidableEq S; inferInstanceAs (DecidableEq (Fin 3 × _))
  | T S => decidableEq S

instance : Add Family := ⟨union⟩
instance : Mul Family := ⟨prod⟩

/-- All connection components. -/
abbrev conn : Family := space + time
/-- Both kinds of first derivatives. -/
abbrev full (S : Family) : Family := T S + d S

/-- The class of terms differentiated once in space. -/
def F₂ : Family :=
  (space + accel) * (curv + conn.full) + time * (space.T + curv) + conn * conn * conn

/-- The class of undifferentiated terms. -/
def F₁ : Family :=
  time.d * (curv + space.T) + (space + accel) * (time.T.d + conn * time.T) +
    (lapse + conn * conn) * (curv + space.full + time.d + conn * conn)

end Family

namespace FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The value of an index in the frame algebra. -/
def value : (S : Family) → S.Index → B
  | .space, h => E.A h.1.succ h.2.1 h.2.2
  | .time, h => E.A 0 h.1 h.2
  | .accel, h => E.a h
  | .curv, h => E.F h.1 h.2.1 h.2.2.1 h.2.2.2
  | .lapse, h => E.d h (E.T E.n)
  | .union S _, .inl h => value S h
  | .union _ S', .inr h => value S' h
  | .prod S S', h => value S h.1 * value S' h.2
  | .d S, h => E.d h.1 (value S h.2)
  | .T S, h => E.T (value S h)

/-- The set of values of a family. -/
def family (S : Family) : Set B := Set.range (E.value S)

theorem family_union (S S' : Family) : E.family (S + S') = E.family S ∪ E.family S' := by
  ext x
  constructor
  · rintro ⟨h | h, rfl⟩
    exacts [.inl ⟨h, rfl⟩, .inr ⟨h, rfl⟩]
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    exacts [⟨.inl h, rfl⟩, ⟨.inr h, rfl⟩]

theorem family_prod (S S' : Family) : E.family (S * S') = E.family S * E.family S' := by
  ext x
  rw [Set.mem_mul]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨h.1, rfl⟩, _, ⟨h.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, rfl⟩, _, ⟨h', rfl⟩, rfl⟩
    exact ⟨(h, h'), rfl⟩

theorem family_d (S : Family) : E.family S.d = {x | ∃ i, ∃ u ∈ E.family S, E.d i u = x} := by
  ext x
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.1, _, ⟨h.2, rfl⟩, rfl⟩
  · rintro ⟨i, _, ⟨h, rfl⟩, rfl⟩
    exact ⟨(i, h), rfl⟩

theorem family_T (S : Family) : E.family S.T = E.T '' E.family S := by
  ext x
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩

theorem family_finite (S : Family) : (E.family S).Finite := Set.finite_range _

/-- Substitution of the lapse in a Laurent polynomial. -/
def coef : ℝ[T;T⁻¹] →+* B := LaurentPolynomial.eval₂ (algebraMap ℝ B) E.n

theorem coef_C (c : ℝ) : E.coef (LaurentPolynomial.C c) = algebraMap ℝ B c :=
  LaurentPolynomial.eval₂_C _ _ _

theorem coef_T (p : ℤ) : E.coef (LaurentPolynomial.T p) = (E.n ^ p : Bˣ) :=
  LaurentPolynomial.eval₂_T _ _ _

/-- Laurent polynomials in the lapse with real coefficients. -/
def laurent : Subalgebra ℝ B where
  toSubsemiring := E.coef.rangeS
  algebraMap_mem' c := ⟨LaurentPolynomial.C c, E.coef_C c⟩

theorem coef_mem (b : ℝ[T;T⁻¹]) : E.coef b ∈ E.laurent := ⟨b, rfl⟩

theorem mem_laurent {x : B} : x ∈ E.laurent ↔ ∃ b, E.coef b = x := Iff.rfl

/-- The coefficients are the finite sums of real multiples of integer
powers of the lapse. -/
theorem mem_laurent_iff {x : B} : x ∈ E.laurent ↔ ∃ (N : ℕ) (c : ℤ → ℝ),
    x = ∑ p ∈ Finset.Icc (-(N : ℤ)) N, c p • ((E.n ^ p : Bˣ) : B) := by
  constructor
  · rintro ⟨b, rfl⟩
    induction b using LaurentPolynomial.induction_on' with
    | add b b' h h' =>
      obtain ⟨N, c, hc⟩ := h
      obtain ⟨N', c', hc'⟩ := h'
      have he (N K : ℕ) (hK : N ≤ K) (c : ℤ → ℝ) :
          ∑ p ∈ Finset.Icc (-(N : ℤ)) N, c p • ((E.n ^ p : Bˣ) : B) =
            ∑ p ∈ Finset.Icc (-(K : ℤ)) K,
              (if p ∈ Finset.Icc (-(N : ℤ)) N then c p else 0) • ((E.n ^ p : Bˣ) : B) := by
        have hs : Finset.Icc (-(N : ℤ)) N ⊆ Finset.Icc (-(K : ℤ)) K :=
          Finset.Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hs fun p _ hp => by rw [if_neg hp, zero_smul]]
        exact Finset.sum_congr rfl fun p hp => by rw [if_pos hp]
      refine ⟨N + N', fun p => (if p ∈ Finset.Icc (-(N : ℤ)) N then c p else 0) +
        (if p ∈ Finset.Icc (-(N' : ℤ)) N' then c' p else 0), ?_⟩
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      rw [hc, hc', he N (N + N') (by omega) c, he N' (N + N') (by omega) c']
    | C_mul_T p a =>
      refine ⟨p.natAbs, fun r => if r = p then a else 0, ?_⟩
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        fun r _ hr => by dsimp only; rw [if_neg hr, zero_smul]]
      dsimp only
      rw [if_pos rfl, map_mul, E.coef_C, E.coef_T, Algebra.smul_def]
  · rintro ⟨N, c, rfl⟩
    have hp (p : ℤ) : ((E.n ^ p : Bˣ) : B) ∈ E.laurent := ⟨_, E.coef_T p⟩
    exact Subalgebra.sum_mem _ fun p _ => Subalgebra.smul_mem _ (hp p) _

/-- The class generated by a family over a coefficient ring. -/
def cls (K : Type*) [CommSemiring K] [Algebra K B] (S : Family) : Submodule K B :=
  Submodule.span K (E.family S)

section Span

variable (K : Type*) [CommSemiring K] [Algebra K B]

theorem value_mem (S : Family) (h : S.Index) : E.value S h ∈ E.cls K S :=
  Submodule.subset_span ⟨h, rfl⟩

theorem cls_union (S S' : Family) : E.cls K (S + S') = E.cls K S ⊔ E.cls K S' := by
  rw [cls, E.family_union, Submodule.span_union]
  rfl

theorem cls_prod (S S' : Family) : E.cls K (S * S') = E.cls K S * E.cls K S' := by
  rw [cls, E.family_prod, ← Submodule.span_mul_span]
  rfl

/-- Real coefficients are a special case of Laurent coefficients. -/
theorem real_mem [SMul ℝ K] [IsScalarTower ℝ K B] {S : Family} {x : B} (h : x ∈ E.cls ℝ S) :
    x ∈ E.cls K S := Submodule.span_le_restrictScalars ℝ K (E.family S) h

end Span

end FrameAlgebra
end Curvature.Connection
