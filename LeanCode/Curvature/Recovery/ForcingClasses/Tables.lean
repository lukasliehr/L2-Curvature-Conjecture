import Curvature.Recovery.ForcingClasses.Products

/-!
# Differentiating the two curl tables

Lemma `st:fd178-1:curl-tables`. A product of the divergence table is a generator (T) of the order
zero, and a product of the other table is a generator (T) of the order one, up to the sign of the
row of the curvature matrix. The family (T) is stable under spatial derivatives. Hence words of
length `m`, respectively `m-1`, give combinations of generators (T) of the order `m`.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery.ForcingClasses

open Connection (Mat Setting sign)
open Connection.Family
open Generators
open LapseWords (dW)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {B : Fin 3 → M → Mat} {m r s : ℕ} {f h k l : M → ℝ}

/-! ### The quadratic generators -/

/-- `d^r A₀ d^s (dTB,TA,dA₀,𝐑)` -/
theorem time_second (hr : r + s = m) (hf : f ∈ jets C r (C.family time))
    (hh : h ∈ jets C s (C.dSet (C.TSet (triple B)) ∪ C.TSet (C.family space) ∪
      C.dSet (C.family time) ∪ curvature C)) : (fun p => f p * h p) ∈ productTerms C B m :=
  .inl (.inl ⟨r,s,hr,.inl (.inl (.inl ⟨f,hf,h,hh,rfl⟩))⟩)

/-- `d^r a d^s T²B` -/
theorem accel_second (hr : r + s = m) (hf : f ∈ jets C r (C.family accel))
    (hh : h ∈ jets C s (C.TSet (C.TSet (triple B)))) :
    (fun p => f p * h p) ∈ productTerms C B m :=
  .inl (.inl ⟨r,s,hr,.inl (.inl (.inr ⟨f,hf,h,hh,rfl⟩))⟩)

/-- `d^r (A,A₀,dB,TB) d^s TA₀` -/
theorem first_time (hr : r + s = m)
    (hf : f ∈ jets C r (C.family space ∪ C.family time ∪ C.dSet (triple B) ∪ C.TSet (triple B)))
    (hh : h ∈ jets C s (C.TSet (C.family time))) : (fun p => f p * h p) ∈ productTerms C B m :=
  .inl (.inl ⟨r,s,hr,.inl (.inr ⟨f,hf,h,hh,rfl⟩)⟩)

/-- `d^r A d^(s+1) A₀` -/
theorem space_gradient (hr : r + s = m) (hf : f ∈ jets C r (C.family space))
    (hh : h ∈ jets C (s + 1) (C.family time)) : (fun p => f p * h p) ∈ productTerms C B m :=
  .inl (.inl ⟨r,s,hr,.inr ⟨f,hf,h,hh,rfl⟩⟩)

/-- `d^r Ta d^s TA` -/
theorem accel_space (hr : r + s + 1 = m) (hf : f ∈ jets C r (C.TSet (C.family accel)))
    (hh : h ∈ jets C s (C.TSet (C.family space))) : (fun p => f p * h p) ∈ productTerms C B m :=
  .inl (.inr ⟨r,s,hr,⟨f,hf,h,hh,rfl⟩⟩)

/-! ### The higher products -/

variable (C B) in
/-- The function is a derivative `d^h` of an entry of `X` for one of the listed pairs `(X,h)`. -/
def Typed (X : List (Field × ℕ)) (f : M → ℝ) : Prop :=
  ∃ x ∈ X, f ∈ jets C x.2 (x.1.entries C B)

theorem Typed.one {x : Field} {n : ℕ} (hf : f ∈ jets C n (x.entries C B)) : Typed C B [(x,n)] f :=
  ⟨_,List.mem_singleton_self _,hf⟩

theorem Typed.mono {X Y : List (Field × ℕ)} (hf : Typed C B X f) (hX : X ⊆ Y) : Typed C B Y f :=
  hf.imp fun _ hx => ⟨hX hx.1,hx.2⟩

theorem typed_conn (hf : f ∈ C.family conn) : Typed C B [(.A,0),(.A₀,0)] f := by
  rw [C.family_union] at hf
  rcases hf with hf | hf
  · exact ⟨(.A,0),by simp,jet_zero hf⟩
  · exact ⟨(.A₀,0),by simp,jet_zero hf⟩

/-- Products of three factors of the total degree `m+3`. -/
theorem triple_mem {X Y Z : List (Field × ℕ)}
    (hX : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, Admissible m [x,y,z]) (hf : Typed C B X f)
    (hh : Typed C B Y h) (hk : Typed C B Z k) :
    (fun p => f p * h p * k p) ∈ productTerms C B m := by
  obtain ⟨x,hx,hf⟩ := hf
  obtain ⟨y,hy,hh⟩ := hh
  obtain ⟨z,hz,hk⟩ := hk
  refine .inr (mem_higher_iff.mpr ⟨_,hX x hx y hy z hz,?_⟩)
  simp only [factorProducts,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact ⟨f,hf,_,⟨h,hh,k,hk,rfl⟩,funext fun p => (mul_assoc _ _ _).symm⟩

/-- Products of four factors of the total degree `m+3`. -/
theorem quadruple_mem {X Y Z W : List (Field × ℕ)}
    (hX : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ w ∈ W, Admissible m [x,y,z,w]) (hf : Typed C B X f)
    (hh : Typed C B Y h) (hk : Typed C B Z k) (hl : Typed C B W l) :
    (fun p => f p * h p * k p * l p) ∈ productTerms C B m := by
  obtain ⟨x,hx,hf⟩ := hf
  obtain ⟨y,hy,hh⟩ := hh
  obtain ⟨z,hz,hk⟩ := hk
  obtain ⟨w,hw,hl⟩ := hl
  refine .inr (mem_higher_iff.mpr ⟨_,hX x hx y hy z hz w hw,?_⟩)
  simp only [factorProducts,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  refine ⟨f,hf,_,⟨h,hh,_,⟨k,hk,l,hl,rfl⟩,rfl⟩,funext fun p => ?_⟩
  change f p * (h p * (k p * l p)) = f p * h p * k p * l p
  ring

/-! ### Signs -/

omit [TopologicalSpace M] in
/-- A product with a constant of modulus at most one. -/
theorem scaled_mem {Q : Set (M → ℝ)} {c : ℝ} (hc : |c| ≤ 1) (hh : h ∈ Q) (he : ∀ p, f p = c * h p) :
    f ∈ lists Q 1 1 := by
  obtain rfl : f = c • h := funext he
  exact (Listed.of_mem hh).smul c (by rwa [mul_one])

/-- An entry of the curvature matrix is a component of the curvature up to the sign of its row. -/
theorem curv_sign (hf : f ∈ C.family curv) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∃ h ∈ curvature C, ∀ p, f p = c * h p := by
  rw [C.family_curv] at hf
  obtain ⟨μ,ν,α,β,rfl⟩ := hf
  refine ⟨sign α,?_,_,⟨μ,ν,α,β,rfl⟩,fun p => ?_⟩
  · rw [sign]
    split_ifs <;> simp
  · rw [C.four_eq_F,Connection.lower,Matrix.of_apply,← mul_assoc,Connection.sign_mul,one_mul]

/-! ### The tables -/

theorem space_accel (hf : f ∈ C.family (space + accel)) : f ∈ C.family space ∪ C.family time := by
  rw [C.family_union] at hf
  exact hf.imp id fun h => accel_subset_time C h

/-- The products of the divergence table are generators (T) of the order zero. -/
theorem divergence_base (hf : f ∈ C.family CurlClasses.divergence) :
    f ∈ lists (productTerms C B 0) 1 1 := by
  rw [CurlClasses.divergence,C.family_union,C.family_union,C.family_union,C.family_union,
    C.family_union,C.family_union] at hf
  rcases hf with (((((hf | hf) | hf) | hf) | hf) | hf) | hf <;> rw [C.family_prod] at hf <;>
    obtain ⟨u,hu,v,hv,rfl⟩ := hf
  · rw [C.family_T] at hv
    exact Listed.of_mem (time_second rfl (jet_zero hu) (jet_zero (.inl (.inl (.inr hv)))))
  · rw [C.family_d] at hv
    exact Listed.of_mem (time_second rfl (jet_zero hu) (jet_zero (.inl (.inr hv))))
  · rw [C.family_d] at hv
    exact Listed.of_mem (space_gradient rfl (jet_zero hu) (jet_gradient (jet_zero hv)))
  · rw [C.family_T] at hv
    exact Listed.of_mem (first_time rfl (jet_zero (.inl (.inl (space_accel hu)))) (jet_zero hv))
  · rw [C.family_T] at hv
    exact Listed.of_mem (first_time rfl (jet_zero (.inl (.inl (.inr hu))))
      (jet_zero (T_accel_subset C hv)))
  · rw [C.family_prod] at hu
    obtain ⟨u,hu,w,hw,rfl⟩ := hu
    exact Listed.of_mem (triple_mem (by decide) (typed_conn hu) (typed_conn hw) (typed_conn hv))
  · obtain ⟨c,hc,w,hw,he⟩ := curv_sign hv
    refine scaled_mem hc (time_second (B := B) rfl (jet_zero (accel_subset_time C hu))
      (jet_zero (.inr hw))) fun p => ?_
    change u p * v p = _
    rw [he]
    ring

/-- The products of the non-divergence table are generators (T) of the order one. -/
theorem source_base (hf : f ∈ C.family CurlClasses.source) :
    f ∈ lists (productTerms C B 1) 1 1 := by
  rw [CurlClasses.source,C.family_union,C.family_union,C.family_union,C.family_union,
    C.family_union,C.family_union] at hf
  rcases hf with (((((hf | hf) | hf) | hf) | hf) | hf) | hf <;> rw [C.family_prod] at hf <;>
    obtain ⟨u,hu,v,hv,rfl⟩ := hf
  · rw [C.family_d] at hu
    rw [C.family_union,C.family_T,C.family_d] at hv
    exact Listed.of_mem (time_second (r := 1) (s := 0) rfl (jet_gradient (jet_zero hu))
      (jet_zero (hv.elim (fun h => .inl (.inl (.inr h))) fun h => .inl (.inr h))))
  · rw [C.family_T] at hu hv
    exact Listed.of_mem (accel_space (r := 0) (s := 0) rfl (jet_zero hu) (jet_zero hv))
  · rw [C.family_d,C.family_d] at hv
    exact Listed.of_mem (space_gradient (r := 0) (s := 1) rfl (jet_zero hu)
      (jet_gradient (jet_gradient (jet_zero hv))))
  · rw [C.family_d,C.family_T] at hv
    exact Listed.of_mem (first_time (r := 0) (s := 1) rfl
      (jet_zero (.inl (.inl (space_accel hu)))) (jet_gradient (jet_zero hv)))
  · rw [C.family_prod] at hu
    obtain ⟨u,hu,w,hw,rfl⟩ := hu
    rw [C.family_union,C.family_union,C.family_union,C.family_T,C.family_d,C.family_d] at hv
    rcases hv with ((hv | hv) | hv) | hv
    · obtain ⟨c,hc,k,hk,he⟩ := curv_sign hv
      refine scaled_mem hc (triple_mem (m := 1) (Z := [(.R,0)]) (by decide) (typed_conn hu)
        (typed_conn hw) (.one (B := B) (jet_zero hk))) fun p => ?_
      change u p * w p * v p = _
      rw [he]
      ring
    · exact Listed.of_mem (triple_mem (Z := [(.TA,0)]) (by decide) (typed_conn hu) (typed_conn hw)
        (.one (jet_zero hv)))
    · exact Listed.of_mem (triple_mem (Z := [(.A,1)]) (by decide) (typed_conn hu) (typed_conn hw)
        (.one (jet_gradient (jet_zero hv))))
    · exact Listed.of_mem (triple_mem (Z := [(.A₀,1)]) (by decide) (typed_conn hu) (typed_conn hw)
        (.one (jet_gradient (jet_zero hv))))
  · rw [C.family_prod] at hu
    obtain ⟨u,hu,w,hw,rfl⟩ := hu
    rw [C.family_T] at hv
    have hu' : u ∈ C.family conn := by
      rw [C.family_union]
      exact space_accel hu
    exact Listed.of_mem (triple_mem (Z := [(.TA₀,0)]) (by decide) (typed_conn hu') (typed_conn hw)
      (.one (jet_zero hv)))
  · rw [C.family_d] at hu
    obtain ⟨c,hc,k,hk,he⟩ := curv_sign hv
    refine scaled_mem hc (time_second (B := B) (r := 1) (s := 0) rfl
      (jet_mono (accel_subset_time C) (jet_gradient (jet_zero hu))) (jet_zero (.inr hk)))
      fun p => ?_
    change u p * v p = _
    rw [he]
    ring

/-- The number of the terms in Lemma `st:fd178-1:curl-tables`. -/
def tableCount (m : ℕ) : ℕ := (m + 3) ^ m

/-- **Lemma** `st:fd178-1:curl-tables`. Let `f` be a product of the divergence table and `|V| = m`,
or a product of the other table and `|V| = m-1`. Then `d_V f` is a real combination of at most
`tableCount m` generators (T) of the order `m` with coefficients of modulus at most one. -/
theorem curl_tables (hB : ∀ l α β, SmoothScalar I fun p => B l p α β) (V : List (Fin 3))
    (hf : f ∈ C.family CurlClasses.divergence ∧ V.length = m ∨
      f ∈ C.family CurlClasses.source ∧ V.length + 1 = m) :
    dW C V f ∈ lists (productTerms C B m) (tableCount m) 1 := by
  rcases hf with ⟨hf,rfl⟩ | ⟨hf,rfl⟩
  · have h := product_word hB V (divergence_base (B := B) hf)
    rwa [mul_one,Nat.zero_add] at h
  · have h := product_word hB V (source_base (B := B) hf)
    rw [mul_one,Nat.add_comm 1] at h
    exact lists_mono subset_rfl (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)) le_rfl h

end Curvature.Recovery.ForcingClasses
