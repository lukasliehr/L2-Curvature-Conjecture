import Curvature.Recovery.TimeWord.Single

/-!
# Several time derivatives of a spatial word

Second part of Lemma `st:fm175-1:time-word`. The commutator `[T^b,d_W]f` is a sum of products of a
receiver `d_V T^c f` and a nonempty list of coefficients `d_U T^e (A_μ)^α_β`. For one time letter
the entries `a` and `R` of the first part are linear in the connection entries. The step from `b`
to `b + 1` uses `[T^(b+1),d_W]f = T([T^b,d_W]f) + [T,d_W]T^b f` and the formula for one time letter
on each coefficient and on the receiver. The proof covers every number of time letters.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.TimeWord

open Connection (D Setting)
open LapseWords (Term dW)

/-- The label of a coefficient `d_U T^e (A_μ)^α_β` in scalar entries. -/
structure Coefficient where
  /-- the spatial word `U` -/
  word : List (Fin 3)
  /-- the number `e` of time letters -/
  time : ℕ
  /-- the frame index `μ` -/
  index : Fin 4
  /-- the row `α` -/
  row : Fin 4
  /-- the column `β` -/
  column : Fin 4

/-- The weight `|U| + 1 + e` of a coefficient. -/
def Coefficient.weight (y : Coefficient) : ℕ := y.word.length + 1 + y.time

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The function `d_U T^e (A_μ)^α_β`. -/
def Coefficient.value (y : Coefficient) : M → ℝ :=
  dW C y.word (C.T^[y.time] fun p => C.A y.index p y.row y.column)

/-- The products `(∏ d_U T^e (A_μ)^α_β) d_V T^c f` with a nonempty list of coefficients and
`|V| + c ≥ 1`, `c + ∑ e ≤ b`, `∑ e ≤ b - 1`, `|V| + c + ∑ (|U| + 1 + e) = n`. In particular each `e`
is at most `b - 1`, so that `e ∈ {0,1}` for `b ≤ 2`. -/
def timeProducts (b n : ℕ) (f : M → ℝ) : Set (M → ℝ) :=
  {F | ∃ (x : List Coefficient) (V : List (Fin 3)) (c : ℕ), x ≠ [] ∧ 1 ≤ V.length + c ∧
    (∀ y ∈ x, y.time + 1 ≤ b) ∧ c + (x.map Coefficient.time).sum ≤ b ∧
    (x.map Coefficient.time).sum + 1 ≤ b ∧ V.length + c + (x.map Coefficient.weight).sum = n ∧
      F = fun p => (x.map fun y => y.value C p).prod * dW C V (C.T^[c] f) p}

variable {C}

theorem iterate_smooth {f : M → ℝ} (hf : SmoothScalar I f) (b : ℕ) :
    SmoothScalar I (C.T^[b] f) := by
  induction b with
  | zero => exact hf
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact ih.directional (C.smooth 0)

theorem value_smooth (y : Coefficient) : SmoothScalar I (y.value C) :=
  dW_smooth C y.word (iterate_smooth (C.smooth_A y.index y.row y.column) y.time)

/-- The bound for each `e` follows from the bound for their sum. -/
theorem mem_timeProducts {b n : ℕ} {f : M → ℝ} (x : List Coefficient) (V : List (Fin 3)) (c : ℕ)
    (hx : x ≠ []) (hV : 1 ≤ V.length + c) (hc : c + (x.map Coefficient.time).sum ≤ b)
    (hb : (x.map Coefficient.time).sum + 1 ≤ b)
    (hn : V.length + c + (x.map Coefficient.weight).sum = n) :
    factors (Coefficient.value C) x * dW C V (C.T^[c] f) ∈ timeProducts C b n f :=
  ⟨x,V,c,hx,hV,fun _ hy => (Nat.succ_le_succ (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem hy))).trans hb,hc,hb,hn,rfl⟩

/-! ### One time letter -/

private theorem lapse_entry (x : Term) :
    factors (fun y => dW C y.1 (C.a y.2)) x =
        factors (Coefficient.value C) (x.map fun y => ⟨y.1,0,0,0,y.2.succ⟩) ∧
      ((x.map fun y => (⟨y.1,0,0,0,y.2.succ⟩ : Coefficient)).map Coefficient.time).sum = 0 ∧
      ((x.map fun y => (⟨y.1,0,0,0,y.2.succ⟩ : Coefficient)).map Coefficient.weight).sum =
        (x.map fun y => y.1.length + 1).sum := by
  induction x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons y x ih =>
    refine ⟨?_,?_,?_⟩
    · rw [List.map_cons,factors_cons,factors_cons,← ih.1]
      refine congrArg (· * _) (congrArg (dW C y.1) (funext fun p => ?_))
      exact (C.temporal_boost y.2 p).1.symm
    · rw [List.map_cons,List.map_cons,List.sum_cons,ih.2.1]
    · rw [List.map_cons,List.map_cons,List.sum_cons,ih.2.2,List.map_cons,List.sum_cons]
      rfl

private theorem shift_entry (U : List (Fin 3)) (l j : Fin 3) : dW C U (C.R l j) =
    Coefficient.value C ⟨U,0,0,j.succ,l.succ⟩ - Coefficient.value C ⟨U,0,l.succ,0,j.succ⟩ := by
  have h : C.R l j = fun p => C.A 0 p j.succ l.succ - C.A l.succ p 0 j.succ := funext fun p => by
    rw [(C.spatial_boost l j p).1,sub_neg_eq_add,add_comm]
    rfl
  rw [h]
  exact funext fun p => dW_sub C U (C.smooth_A 0 j.succ l.succ) (C.smooth_A l.succ 0 j.succ) p

section Letter

variable {f : M → ℝ} (hf : SmoothScalar I f)
include hf

/-- **Lemma `st:fm175-1:time-word`, one time letter.** For `W` empty or not, `[T,d_W]f` is a sum of
at most `2 N_|W|` products of a receiver `d_V T^c f` and coefficients `d_U (A_μ)^α_β`. -/
theorem time_letter (W : List (Fin 3)) : (fun p => C.T (dW C W f) p - dW C W (C.T f) p) ∈
    lists (timeProducts C 1 (W.length + 1) f) (wordCount W.length * 2) 1 := by
  rw [← one_mul (1:ℝ)]
  refine Listed.bind (φ := id) (fun _ _ _ _ => rfl) (time_word hf W) zero_le_one ?_
  rintro _ (⟨x,V,hx,hn,rfl⟩ | ⟨x,U,V,l,j,b,hV,hn,rfl⟩)
  · obtain ⟨h₁,h₂,h₃⟩ := lapse_entry (C := C) x
    have h := mem_timeProducts (C := C) (b := 1) (n := W.length + 1) (f := f)
      (x.map fun y => ⟨y.1,0,0,0,y.2.succ⟩) V 1 (by
        rw [Ne,List.map_eq_nil_iff]
        rintro rfl
        exact absurd hx (by simp)) (Nat.le_add_left _ _) (by rw [h₂]) (by rw [h₂]) (by
        rw [h₃]
        omega)
    rw [← h₁] at h
    exact (Listed.of_mem h).mono subset_rfl one_le_two le_rfl
  · obtain ⟨h₁,h₂,h₃⟩ := lapse_entry (C := C) x
    have h (y : Coefficient) (hy : y.time = 0) (hU : y.word.length = U.length) :
        factors (fun y => dW C y.1 (C.a y.2)) x * y.value C * dW C V f ∈
          timeProducts C 1 (W.length + 1) f := by
      have h := mem_timeProducts (C := C) (b := 1) (n := W.length + 1) (f := f)
        ((x.map fun y => ⟨y.1,0,0,0,y.2.succ⟩) ++ [y]) V 0 (by simp) (by omega) (by
          rw [List.map_append,List.sum_append,h₂,List.map_singleton,List.sum_singleton,hy]
          exact zero_le_one) (by
          rw [List.map_append,List.sum_append,h₂,List.map_singleton,List.sum_singleton,hy]) (by
          rw [List.map_append,List.sum_append,h₃,List.map_singleton,List.sum_singleton,
            Coefficient.weight,hy,hU]
          omega)
      rwa [factors_append,factors_single,← h₁] at h
    have he : (fun p => (x.map fun y => dW C y.1 (C.a y.2) p).prod * dW C U (C.R l j) p *
        dW C V f p) =
          factors (fun y => dW C y.1 (C.a y.2)) x * Coefficient.value C ⟨U,0,0,j.succ,l.succ⟩ *
              dW C V f -
            factors (fun y => dW C y.1 (C.a y.2)) x * Coefficient.value C ⟨U,0,l.succ,0,j.succ⟩ *
              dW C V f := by
      rw [← sub_mul,← mul_sub,← shift_entry]
      rfl
    rw [id,he]
    exact Listed.sub (Listed.of_mem (h _ rfl rfl)) (Listed.of_mem (h _ rfl rfl))

end Letter

/-! ### A further time letter -/

/-- A time letter on a coefficient. -/
private theorem coefficient_time (y : Coefficient) : C.T (y.value C) ∈
    lists {F | ∃ z : List Coefficient, (z ≠ [] ∧
      (z.map Coefficient.weight).sum = y.weight + 1 ∧ (z.map Coefficient.time).sum ≤ y.time + 1) ∧
        F = factors (Coefficient.value C) z} (1 + wordCount y.word.length * 2) 1 := by
  obtain ⟨U,e,μ,α,β⟩ := y
  set u : M → ℝ := fun p => C.A μ p α β with hu
  have hs : SmoothScalar I (C.T^[e] u) := iterate_smooth (C.smooth_A μ α β) e
  have he : C.T (Coefficient.value C ⟨U,e,μ,α,β⟩) = Coefficient.value C ⟨U,e + 1,μ,α,β⟩ +
      fun p => C.T (dW C U (C.T^[e] u)) p - dW C U (C.T (C.T^[e] u)) p := by
    funext p
    rw [Pi.add_apply,Coefficient.value,Coefficient.value,Function.iterate_succ_apply']
    exact (add_sub_cancel _ _).symm
  rw [he]
  refine Listed.add (Listed.of_mem ⟨[⟨U,e + 1,μ,α,β⟩],⟨by simp,?_,?_⟩,(factors_single _ _).symm⟩)
    (Listed.mono (time_letter hs U) ?_ le_rfl le_rfl)
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Coefficient.weight]
    omega
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    exact le_rfl
  · rintro _ ⟨x,V,c,hx,hV,-,hc,hb,hn,rfl⟩
    refine ⟨x ++ [⟨V,c + e,μ,α,β⟩],⟨by simp,?_,?_⟩,?_⟩
    · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Coefficient.weight] at hn ⊢
      omega
    · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil]
      omega
    · rw [factors_append,factors_single,Coefficient.value,Function.iterate_add_apply]
      rfl

variable {f : M → ℝ} (hf : SmoothScalar I f) {b n N : ℕ} {F : M → ℝ}
include hf

theorem timeProducts_smooth : ∀ F ∈ timeProducts C b n f, SmoothScalar I F := by
  rintro _ ⟨x,V,c,-,-,-,-,-,-,rfl⟩
  exact (factors_smooth value_smooth x).mul (dW_smooth C V (iterate_smooth hf c))

/-- A time letter on a product of coefficients and a receiver. -/
private theorem product_time (h : F ∈ timeProducts C b n f) : C.T F ∈
    lists (timeProducts C (b + 1) (n + 1) f) ((n + 1) * (1 + wordCount n * 2)) 1 := by
  obtain ⟨x,V,c,hx,hV,-,hc,hb,hn,rfl⟩ := h
  have hs := iterate_smooth (C := C) hf c
  have hw (y : Coefficient) (hy : y ∈ x) : y.word.length ≤ n := by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f :=
      Coefficient.weight) hy)
    rw [Coefficient.weight] at this
    omega
  have hl : x.length ≤ n := by
    have h (x : List Coefficient) : x.length ≤ (x.map Coefficient.weight).sum := by
      induction x with
      | nil => exact le_rfl
      | cons y x ih =>
        rw [List.length_cons,List.map_cons,List.sum_cons,Coefficient.weight]
        omega
    have := h x
    omega
  have h₁ := factors_derive (X := C.e 0) (K := 1 + wordCount n * 2) (value_smooth (C := C)) x
    fun y hy => lists_mono subset_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right 2
      (wordCount_mono (hw y hy))) 1) le_rfl (coefficient_time y)
  have h₂ : C.T (factors (Coefficient.value C) x) * dW C V (C.T^[c] f) ∈
      lists (timeProducts C (b + 1) (n + 1) f) (x.length * (1 + wordCount n * 2)) 1 := by
    refine Listed.map (LinearMap.mulRight ℝ (dW C V (C.T^[c] f))) h₁ ?_
    rintro _ ⟨x₁,y,x₂,z,rfl,⟨hz,hz₁,hz₂⟩,rfl⟩
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at hc hb hn
    refine mem_timeProducts _ V c (by simp [hz]) hV ?_ ?_ ?_ <;>
      simp only [List.map_append,List.sum_append] <;> omega
  have h₃ : factors (Coefficient.value C) x * dW C V (C.T^[c + 1] f) ∈
      timeProducts C (b + 1) (n + 1) f :=
    mem_timeProducts x V (c + 1) hx (by omega) (by omega) (by omega) (by omega)
  have h₄ : factors (Coefficient.value C) x *
      (fun p => C.T (dW C V (C.T^[c] f)) p - dW C V (C.T (C.T^[c] f)) p) ∈
        lists (timeProducts C (b + 1) (n + 1) f) (wordCount n * 2) 1 := by
    refine lists_mono subset_rfl (Nat.mul_le_mul_right 2 (wordCount_mono (by omega))) le_rfl
      (Listed.map (LinearMap.mulLeft ℝ (factors (Coefficient.value C) x)) (time_letter hs V) ?_)
    rintro _ ⟨x',V',c',hx',hV',-,hc',hb',hn',rfl⟩
    have h := mem_timeProducts (C := C) (b := b + 1) (n := n + 1) (f := f) (x ++ x') V' (c' + c)
      (by simp [hx]) (by omega) (by rw [List.map_append,List.sum_append]; omega)
      (by rw [List.map_append,List.sum_append]; omega)
      (by rw [List.map_append,List.sum_append]; omega)
    rw [factors_append,Function.iterate_add_apply,mul_assoc] at h
    exact h
  have he : C.T (fun p => (x.map fun y => y.value C p).prod * dW C V (C.T^[c] f) p) =
      C.T (factors (Coefficient.value C) x) * dW C V (C.T^[c] f) +
        (factors (Coefficient.value C) x * dW C V (C.T^[c + 1] f) +
          factors (Coefficient.value C) x *
            fun p => C.T (dW C V (C.T^[c] f)) p - dW C V (C.T (C.T^[c] f)) p) := by
    funext p
    refine (Connection.action_mul (factors_smooth value_smooth x) (dW_smooth C V hs) p).trans ?_
    rw [Function.iterate_succ_apply']
    simp only [Pi.add_apply,Pi.mul_apply]
    change C.T (factors (Coefficient.value C) x) p * _ + _ * C.T (dW C V (C.T^[c] f)) p = _
    ring
  rw [he]
  refine Listed.mono (Listed.add h₂ (Listed.add (Listed.of_mem h₃) h₄)) subset_rfl ?_ le_rfl
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _

/-- The number of terms for `b` time letters and a word of length `n`. -/
def timeCount : ℕ → ℕ → ℕ
  | 0,_ => 0
  | b + 1,n => timeCount b n * ((n + b + 1) * (1 + wordCount (n + b) * 2)) + wordCount n * 2

/-- **Lemma `st:fm175-1:time-word`, second part.** For every number `b` of time letters and every
spatial word `W`, `[T^b,d_W]f` is a sum of at most `timeCount b |W|` products of a receiver
`d_V T^c f` and a nonempty list of coefficients `d_U T^e (A_μ)^α_β` of total degree `|W| + b`, with
coefficients of modulus at most one. -/
theorem time_words (b : ℕ) (W : List (Fin 3)) :
    (fun p => C.T^[b] (dW C W f) p - dW C W (C.T^[b] f) p) ∈
      lists (timeProducts C b (W.length + b) f) (timeCount b W.length) 1 := by
  induction b with
  | zero =>
    have he : (fun p => C.T^[0] (dW C W f) p - dW C W (C.T^[0] f) p) = 0 :=
      funext fun p => sub_self (dW C W f p)
    rw [he]
    exact lists_zero _ _ _
  | succ b ih =>
    have hs := iterate_smooth (C := C) hf b
    have hd := iterate_smooth (C := C) (dW_smooth C W hf) b
    have h₁ := Listed.bind (T := timeProducts C (b + 1) (W.length + b + 1) f)
      (K := (W.length + b + 1) * (1 + wordCount (W.length + b) * 2)) (β := 1) (φ := D I (C.e 0))
      (fun _ c _ hu => action_sum c fun k => timeProducts_smooth hf _ (hu k)) ih zero_le_one
      fun _ hu => product_time hf hu
    have h₂ : (fun p => C.T (dW C W (C.T^[b] f)) p - dW C W (C.T (C.T^[b] f)) p) ∈
        lists (timeProducts C (b + 1) (W.length + b + 1) f) (wordCount W.length * 2) 1 := by
      refine lists_mono ?_ le_rfl le_rfl (time_letter hs W)
      rintro _ ⟨x,V,c,hx,hV,-,hc,hb,hn,rfl⟩
      have h := mem_timeProducts (C := C) (b := b + 1) (n := W.length + b + 1) (f := f) x V (c + b)
        hx (by omega) (by omega) (by omega) (by omega)
      rw [Function.iterate_add_apply] at h
      exact h
    have he : (fun p => C.T^[b + 1] (dW C W f) p - dW C W (C.T^[b + 1] f) p) =
        D I (C.e 0) (fun p => C.T^[b] (dW C W f) p - dW C W (C.T^[b] f) p) +
          fun p => C.T (dW C W (C.T^[b] f)) p - dW C W (C.T (C.T^[b] f)) p := by
      funext p
      have h : D I (C.e 0) (fun p => C.T^[b] (dW C W f) p - dW C W (C.T^[b] f) p) p =
          C.T (C.T^[b] (dW C W f)) p - C.T (dW C W (C.T^[b] f)) p :=
        composite_sub C.smooth [0] hd (dW_smooth C W hs) p
      rw [Pi.add_apply,h,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (sub_add_sub_cancel _ _ _).symm
    rw [he]
    rw [one_mul] at h₁
    exact Listed.add h₁ h₂

end Setting

end Curvature.Recovery.TimeWord
