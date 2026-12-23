import Curvature.Aggregation.PreparedPair.SpatialTerms

/-!
# The contractions of the spatial symbol at one point

For Lemma `st:fd137-2:spatial-monomials`. At one point the scalar `M` is a combination of the
metric, the normals, the vector `X'` and the coefficients `χ, ζ, d` of the first function,
`χ', τ', d'` of the second one, `k` and `ℓ`. In an orthonormal frame of the slice each of the eleven
contractions of `SpatialTerm`, with `F` in front of the first array and `X'` at the end of the
second one, is the corresponding product of `F` with one summand of `M`. The coefficients enter only
through their components, so that the same statement serves for two arbitrary functions and for two
angles.
-/

noncomputable section

namespace Curvature.Aggregation.PreparedPair

open Angular.Assembled (NormalMonomial PairVector)
open CapInputs
open Chart (Form)

/-! ### Arrays -/

/-- The ordered tensor product of the listed coefficients and an array. -/
def fieldProduct (A : (C : CapField) → Slots C.rank) {r : ℕ} (x : Slots r) :
    (L : List CapField) → Slots (fieldRank r L)
  | [] => x
  | C :: L => tensorProd (A C) (fieldProduct A x L)

/-- The ordered tensor product of the listed outside coefficients, or the scalar `1`. -/
def outsideTensor (O : (K : OutsideField) → Slots K.rank) :
    (L : List OutsideField) → Slots (outsideRank L)
  | [] => WithLp.toLp 2 fun _ => 1
  | K :: L => tensorProd (O K) (outsideTensor O L)

/-- The full metric contraction of a term: the monomial `T`, the coefficient of the first angle with
the array `x`, the coefficient of the second angle with the array `y`, the outside coefficient. -/
def SpatialTerm.value (t : SpatialTerm) (T : (Fin t.slots → Fin 3) → ℝ)
    (A A' : (C : CapField) → Slots C.rank) (O : (K : OutsideField) → Slots K.rank)
    (x : Slots 0) (y : Slots 1) : ℂ :=
  t.contraction.toContraction.value T (fieldProduct A x t.first) (fieldProduct A' y t.second)
    (outsideTensor O t.outside)

/-! ### The point -/

/-- The metric, the normals, the coefficients and the vector `X'` at one point. The tensors `χ`, `ζ`
and the scalar `d` belong to the first function, `χ'`, `τ'` and `d'` to the second one. The vector
`ℓ = ∇log n` is called `acc`. -/
structure SpatialPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : Form E
  N : E
  N' : E
  chi : Form E
  zeta : E →L[ℝ] ℝ
  d : ℝ
  chi' : Form E
  tau' : ℝ
  d' : ℝ
  k : Form E
  acc : E
  X : E

namespace SpatialPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : SpatialPoint E)

/-- `s = g(N,N')`. -/
def s : ℝ := D.g D.N D.N'

/-- `q = s-1`. -/
def q : ℝ := D.s - 1

/-- `U = N-sN'`. -/
def U : E := D.N - D.s • D.N'

/-- `V = N'-sN`. -/
def V : E := D.N' - D.s • D.N

/-- The formula for the scalar `M`. -/
def symbol : ℝ :=
  ((D.tau' + D.d + D.d') * D.g D.U D.X + D.chi D.V D.X - D.chi' D.U D.X) / D.q ^ 2 -
    2 * D.chi D.V D.V * D.g D.U D.X / D.q ^ 3 +
    (2 * D.zeta D.V - D.k D.N (D.N - D.N')) * D.g D.U D.X / D.q ^ 2 +
    (D.g D.acc D.X - D.k D.N' D.X - D.zeta D.X) / D.q

/-- The summands of `M` without their numerical factors. -/
def summand : SpatialTerm → ℝ
  | .tau' => D.tau' * D.g D.U D.X / D.q ^ 2
  | .d => D.d * D.g D.U D.X / D.q ^ 2
  | .d' => D.d' * D.g D.U D.X / D.q ^ 2
  | .chi => D.chi D.V D.X / D.q ^ 2
  | .chi' => D.chi' D.U D.X / D.q ^ 2
  | .chiVV => D.chi D.V D.V * D.g D.U D.X / D.q ^ 3
  | .zetaV => D.zeta D.V * D.g D.U D.X / D.q ^ 2
  | .kD => D.k D.N (D.N - D.N') * D.g D.U D.X / D.q ^ 2
  | .zeta => D.zeta D.X / D.q
  | .lapse => D.g D.acc D.X / D.q
  | .kN' => D.k D.N' D.X / D.q

/-- The scalar `M` is the sum of the eleven summands with their numerical factors. -/
theorem symbol_eq : D.symbol = ∑ t : SpatialTerm, t.coeff * D.summand t := by
  have h : (Finset.univ : Finset SpatialTerm) =
      {.tau',.d,.d',.chi,.chi',.chiVV,.zetaV,.kD,.zeta,.lapse,.kN'} := rfl
  rw [h,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [symbol,summand,SpatialTerm.coeff]
  ring

/-- The arrays `A`, `A'` and `O` contain the components of the coefficients in the frame `c`. -/
structure Arrays (c : Fin 3 → E) (A A' : (C : CapField) → Slots C.rank)
    (O : (K : OutsideField) → Slots K.rank) : Prop where
  chi : ∀ J : Fin 2 → Fin 3, A .chi J = (D.chi (c (J 0)) (c (J 1)) : ℂ)
  zeta : ∀ J : Fin 1 → Fin 3, A .zeta J = (D.zeta (c (J 0)) : ℂ)
  d : ∀ J : Fin 0 → Fin 3, A .d J = (D.d : ℂ)
  chi' : ∀ J : Fin 2 → Fin 3, A' .chi J = (D.chi' (c (J 0)) (c (J 1)) : ℂ)
  tau' : ∀ J : Fin 0 → Fin 3, A' .tau J = (D.tau' : ℂ)
  d' : ∀ J : Fin 0 → Fin 3, A' .d J = (D.d' : ℂ)
  k : ∀ J : Fin 2 → Fin 3, O .k J = (D.k (c (J 0)) (c (J 1)) : ℂ)
  acc : ∀ J : Fin 1 → Fin 3, O .acc J = (D.g D.acc (c (J 0)) : ℂ)

end SpatialPoint

/-! ### Sums over the entries -/

section Sums

variable {M : Type*} [AddCommMonoid M]

private theorem sum_cons {n : ℕ} (f : (Fin (n + 1) → Fin 3) → M) :
    ∑ I, f I = ∑ i, ∑ J : Fin n → Fin 3, f (Matrix.vecCons i J) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 3).sum_comp,Fintype.sum_prod_type]
  rfl

private theorem sum_one (f : (Fin 1 → Fin 3) → M) : ∑ I, f I = ∑ i, f ![i] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg (fun J => f (Matrix.vecCons i J)) (Subsingleton.elim _ _)

private theorem sum_two (f : (Fin 2 → Fin 3) → M) : ∑ I, f I = ∑ i, ∑ j, f ![i,j] := by
  rw [sum_cons]
  exact Finset.sum_congr rfl fun i _ => sum_one fun J => f (Matrix.vecCons i J)

private theorem sum_three (f : (Fin 3 → Fin 3) → M) :
    ∑ I, f I = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  rw [sum_cons]
  exact Finset.sum_congr rfl fun i _ => sum_two fun J => f (Matrix.vecCons i J)

end Sums

/-! ### Components in the frame -/

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Form E} {c : Fin 3 → E}

private theorem framed_comb {v w : E} (hv : v = ∑ i, g v (c i) • c i)
    (hw : w = ∑ i, g w (c i) • c i) (r : ℝ) :
    v - r • w = ∑ i, g (v - r • w) (c i) • c i := by
  have h (i : Fin 3) : g (v - r • w) (c i) • c i =
      g v (c i) • c i - r • (g w (c i) • c i) := by
    rw [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,sub_smul,mul_smul]
  rw [Finset.sum_congr rfl fun i _ => h i,Finset.sum_sub_distrib,← Finset.smul_sum,← hv,← hw]

private theorem framed_linear (a : E →L[ℝ] ℝ) {v : E} (hv : v = ∑ i, g v (c i) • c i) :
    a v = ∑ i, g v (c i) * a (c i) := by
  have h := congrArg a hv
  rw [map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul])

private theorem framed_form (B : Form E) {v w : E} (hv : v = ∑ i, g v (c i) • c i)
    (hw : w = ∑ i, g w (c i) • c i) :
    B v w = ∑ i, ∑ j, g v (c i) * (g w (c j) * B (c i) (c j)) := by
  have h : B v w = B.flip w v := rfl
  rw [h,framed_linear (B.flip w) hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg _ (framed_linear (B (c i)) hw)

/-- The components of a monomial without scalar factors and internal pairings. -/
private theorem slots_value {o : ℕ} (f : Fin o → PairVector) (a : ℕ) (n n' : E)
    (J : Fin o → Fin 3) : (⟨[],[],f,a,0⟩ : NormalMonomial o).value (fun u v => g u v)
      (fun u i => g u (c i)) n n' J =
        (∏ i, g ((f i).eval (g n n') n n') (c (J i))) / (g n n' - 1) ^ a := by
  simp only [NormalMonomial.value,List.map_nil,List.prod_nil,one_mul,pow_zero,mul_one]

end Frame

/-! ### The contractions as sums -/

section Values

variable (A A' : (C : CapField) → Slots C.rank) (O : (K : OutsideField) → Slots K.rank)
    (x : Slots 0) (y : Slots 1)

private theorem value_tau' (T : (Fin 1 → Fin 3) → ℝ) :
    SpatialTerm.value .tau' T A A' O x y = ∑ I : Fin 1 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      (x (fun _ => I 0) * (A' .tau (fun _ => I 0) * y fun _ => I 0) * 1) := rfl

private theorem value_d (T : (Fin 1 → Fin 3) → ℝ) :
    SpatialTerm.value .d T A A' O x y = ∑ I : Fin 1 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      ((A .d (fun _ => I 0) * x fun _ => I 0) * y (fun _ => I 0) * 1) := rfl

private theorem value_d' (T : (Fin 1 → Fin 3) → ℝ) :
    SpatialTerm.value .d' T A A' O x y = ∑ I : Fin 1 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      (x (fun _ => I 0) * (A' .d (fun _ => I 0) * y fun _ => I 0) * 1) := rfl

private theorem value_chi (T : (Fin 1 → Fin 3) → ℝ) :
    SpatialTerm.value .chi T A A' O x y = ∑ I : Fin 2 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      ((A .chi (fun i : Fin 2 => I (![0,1] i)) * x fun i => I (![0,1] (Fin.natAdd 2 i))) *
        y (fun _ => I 1) * 1) := rfl

private theorem value_chi' (T : (Fin 1 → Fin 3) → ℝ) :
    SpatialTerm.value .chi' T A A' O x y = ∑ I : Fin 2 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      (x (fun i => I (![] i)) * (A' .chi (fun i : Fin 2 => I (![0,1,1] (Fin.castAdd 1 i))) *
        y fun i => I (![0,1,1] (Fin.natAdd 2 i))) * 1) := rfl

private theorem value_chiVV (T : (Fin 3 → Fin 3) → ℝ) :
    SpatialTerm.value .chiVV T A A' O x y = ∑ I : Fin 3 → Fin 3, (1:ℂ) *
      (T fun i => I (![0,1,2] i) : ℂ) * ((A .chi (fun i : Fin 2 => I (![0,1] i)) *
        x fun i => I (![0,1] (Fin.natAdd 2 i))) * y (fun _ => I 2) * 1) := rfl

private theorem value_zetaV (T : (Fin 2 → Fin 3) → ℝ) :
    SpatialTerm.value .zetaV T A A' O x y = ∑ I : Fin 2 → Fin 3, (1:ℂ) *
      (T fun i => I (![0,1] i) : ℂ) * ((A .zeta (fun _ : Fin 1 => I 0) * x fun _ => I 0) *
        y (fun _ => I 1) * 1) := rfl

private theorem value_kD (T : (Fin 3 → Fin 3) → ℝ) :
    SpatialTerm.value .kD T A A' O x y = ∑ I : Fin 3 → Fin 3, (1:ℂ) *
      (T fun i => I (![1,2,0] i) : ℂ) * (x (fun i => I (![] i)) * y (fun _ => I 2) *
        (O .k (fun i : Fin 2 => I (![0,1] i)) * 1)) := rfl

private theorem value_zeta (T : (Fin 0 → Fin 3) → ℝ) :
    SpatialTerm.value .zeta T A A' O x y = ∑ I : Fin 1 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      ((A .zeta (fun _ : Fin 1 => I 0) * x fun _ => I 0) * y (fun _ => I 0) * 1) := rfl

private theorem value_lapse (T : (Fin 0 → Fin 3) → ℝ) :
    SpatialTerm.value .lapse T A A' O x y = ∑ I : Fin 1 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      (x (fun _ => I 0) * y (fun _ => I 0) * (O .acc (fun _ : Fin 1 => I 0) * 1)) := rfl

private theorem value_kN' (T : (Fin 1 → Fin 3) → ℝ) :
    SpatialTerm.value .kN' T A A' O x y = ∑ I : Fin 2 → Fin 3, (1:ℂ) * (T fun _ => I 0 : ℂ) *
      (x (fun i => I (![] i)) * y (fun _ => I 1) *
        (O .k (fun i : Fin 2 => I (![0,1] i)) * 1)) := rfl

end Values

namespace SpatialPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : SpatialPoint E}
    {c : Fin 3 → E} {A A' : (C : CapField) → Slots C.rank} {O : (K : OutsideField) → Slots K.rank}

/-- The contraction of a term is `F` times the summand of `M`. The normals and `X'` are the sums of
their components in the frame, `x = F` and `y` contains the components of `X'`. -/
theorem term_value (h : D.Arrays c A A' O) (hN : D.N = ∑ i, D.g D.N (c i) • c i)
    (hN' : D.N' = ∑ i, D.g D.N' (c i) • c i) (hX : D.X = ∑ i, D.g D.X (c i) • c i) {F : ℝ}
    {x : Slots 0} {y : Slots 1} (hx : ∀ J, x J = (F : ℂ))
    (hy : ∀ J, y J = (D.g D.X (c (J 0)) : ℂ)) (t : SpatialTerm) :
    t.value (t.monomial.value (fun u v => D.g u v) (fun u i => D.g u (c i)) D.N D.N') A A' O x y =
      ((F * D.summand t : ℝ) : ℂ) := by
  have hU : D.U = ∑ i, D.g D.U (c i) • c i := framed_comb hN hN' D.s
  have hV : D.V = ∑ i, D.g D.V (c i) • c i := framed_comb hN' hN D.s
  have hD : D.N - D.N' = ∑ i, D.g (D.N - D.N') (c i) • c i := by
    have h₁ := framed_comb hN hN' 1
    rwa [one_smul] at h₁
  have e (u : E) : D.g u D.X = ∑ i, D.g D.X (c i) * D.g u (c i) := framed_linear (D.g u) hX
  have hc {n : ℕ} {f : (Fin n → Fin 3) → ℂ} {r : (Fin n → Fin 3) → ℝ} {R : ℝ}
      (h₁ : ∀ I, f I = (r I : ℂ)) (h₂ : ∑ I, r I = R) : ∑ I, f I = (R : ℂ) := by
    rw [Finset.sum_congr rfl fun I _ => h₁ I,← Complex.ofReal_sum,h₂]
  -- the product of a scalar with `W·X'`
  have one (B : ℝ) (W : E) (a : ℕ) : ∑ I : Fin 1 → Fin 3,
      D.g W (c (I 0)) / D.q ^ a * (B * F * D.g D.X (c (I 0))) =
        F * (B * D.g W D.X / D.q ^ a) := by
    rw [sum_one,e W]
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero]
    ring
  -- the bilinear forms `B(W,X')`
  have two (B : Form E) (W : E) (hW : W = ∑ i, D.g W (c i) • c i) (a : ℕ) :
      ∑ I : Fin 2 → Fin 3, D.g W (c (I 0)) / D.q ^ a *
        (B (c (I 0)) (c (I 1)) * F * D.g D.X (c (I 1))) = F * (B W D.X / D.q ^ a) := by
    rw [sum_two,framed_form B hW hX]
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  -- the linear forms `a(X')`
  have lin (B : E →L[ℝ] ℝ) : ∑ I : Fin 1 → Fin 3,
      1 / D.q ^ 1 * (B (c (I 0)) * F * D.g D.X (c (I 0))) = F * (B D.X / D.q) := by
    rw [sum_one,framed_linear B hX]
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero]
    ring
  -- the products `B(W,W')(U·X')`
  have three (B : Form E) (W W' : E) (hW : W = ∑ i, D.g W (c i) • c i)
      (hW' : W' = ∑ i, D.g W' (c i) • c i) (a : ℕ) : ∑ I : Fin 3 → Fin 3,
      D.g W (c (I 0)) * D.g W' (c (I 1)) * D.g D.U (c (I 2)) / D.q ^ a *
        (B (c (I 0)) (c (I 1)) * F * D.g D.X (c (I 2))) =
          F * (B W W' * D.g D.U D.X / D.q ^ a) := by
    rw [sum_three,framed_form B hW hW',e D.U]
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    ring
  -- the monomials with at most one slot
  have m₀ (J : Fin 0 → Fin 3) : (⟨[],[],![],1,0⟩ : NormalMonomial 0).value (fun u v => D.g u v)
      (fun u i => D.g u (c i)) D.N D.N' J = 1 / D.q ^ 1 := by
    rw [slots_value,Fin.prod_univ_zero]
    rfl
  have m₁ (f : PairVector) (a : ℕ) (J : Fin 1 → Fin 3) :
      (⟨[],[],![f],a,0⟩ : NormalMonomial 1).value (fun u v => D.g u v) (fun u i => D.g u (c i))
        D.N D.N' J = D.g (f.eval D.s D.N D.N') (c (J 0)) / D.q ^ a := by
    rw [slots_value,Fin.prod_univ_one]
    rfl
  have m₂ (J : Fin 2 → Fin 3) : (⟨[],[],![.V,.U],2,0⟩ : NormalMonomial 2).value
      (fun u v => D.g u v) (fun u i => D.g u (c i)) D.N D.N' J =
        D.g D.V (c (J 0)) * D.g D.U (c (J 1)) / D.q ^ 2 := by
    rw [slots_value,Fin.prod_univ_two]
    rfl
  have m₃ (f f' f'' : PairVector) (a : ℕ) (J : Fin 3 → Fin 3) :
      (⟨[],[],![f,f',f''],a,0⟩ : NormalMonomial 3).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g (f.eval D.s D.N D.N') (c (J 0)) *
          D.g (f'.eval D.s D.N D.N') (c (J 1)) * D.g (f''.eval D.s D.N D.N') (c (J 2)) /
            D.q ^ a := by
    rw [slots_value,Fin.prod_univ_three]
    rfl
  cases t with
  | tau' =>
    have T (J : Fin 1 → Fin 3) : (SpatialTerm.tau'.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g D.U (c (J 0)) / D.q ^ 2 := m₁ .U 2 J
    refine (value_tau' A A' O x y _).trans (hc (fun I => ?_) (one D.tau' D.U 2))
    rw [T,hx,h.tau',hy]
    push_cast
    ring
  | d =>
    have T (J : Fin 1 → Fin 3) : (SpatialTerm.d.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g D.U (c (J 0)) / D.q ^ 2 := m₁ .U 2 J
    refine (value_d A A' O x y _).trans (hc (fun I => ?_) (one D.d D.U 2))
    rw [T,hx,h.d,hy]
    push_cast
    ring
  | d' =>
    have T (J : Fin 1 → Fin 3) : (SpatialTerm.d'.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g D.U (c (J 0)) / D.q ^ 2 := m₁ .U 2 J
    refine (value_d' A A' O x y _).trans (hc (fun I => ?_) (one D.d' D.U 2))
    rw [T,hx,h.d',hy]
    push_cast
    ring
  | chi =>
    have T (J : Fin 1 → Fin 3) : (SpatialTerm.chi.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g D.V (c (J 0)) / D.q ^ 2 := m₁ .V 2 J
    refine (value_chi A A' O x y _).trans (hc (fun I => ?_) (two D.chi D.V hV 2))
    rw [T,hx,h.chi,hy]
    push_cast
    ring
  | chi' =>
    have T (J : Fin 1 → Fin 3) : (SpatialTerm.chi'.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g D.U (c (J 0)) / D.q ^ 2 := m₁ .U 2 J
    refine (value_chi' A A' O x y _).trans (hc (fun I => ?_) (two D.chi' D.U hU 2))
    rw [T,hx,h.chi',hy]
    push_cast
    ring
  | chiVV =>
    have T (J : Fin 3 → Fin 3) : (SpatialTerm.chiVV.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g D.V (c (J 0)) * D.g D.V (c (J 1)) *
          D.g D.U (c (J 2)) / D.q ^ 3 := m₃ .V .V .U 3 J
    refine (value_chiVV A A' O x y _).trans (hc (fun I => ?_) (three D.chi D.V D.V hV hV 3))
    rw [T,hx,h.chi,hy]
    push_cast
    ring
  | zetaV =>
    have T (J : Fin 2 → Fin 3) : (SpatialTerm.zetaV.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J =
          D.g D.V (c (J 0)) * D.g D.U (c (J 1)) / D.q ^ 2 := m₂ J
    have hs : ∑ I : Fin 2 → Fin 3, D.g D.V (c (I 0)) * D.g D.U (c (I 1)) / D.q ^ 2 *
        (D.zeta (c (I 0)) * F * D.g D.X (c (I 1))) =
          F * (D.zeta D.V * D.g D.U D.X / D.q ^ 2) := by
      rw [sum_two,framed_linear D.zeta hV,e D.U]
      simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    refine (value_zetaV A A' O x y _).trans (hc (fun I => ?_) hs)
    rw [T,hx,h.zeta,hy]
    push_cast
    ring
  | kD =>
    have T (J : Fin 3 → Fin 3) : (SpatialTerm.kD.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g (D.N - D.N') (c (J 0)) * D.g D.U (c (J 1)) *
          D.g D.N (c (J 2)) / D.q ^ 2 := m₃ .D .U .N 2 J
    refine (value_kD A A' O x y _).trans (hc (fun I => ?_) (three D.k D.N (D.N - D.N') hN hD 2))
    rw [T,hx,h.k,hy]
    push_cast
    ring
  | zeta =>
    have T (J : Fin 0 → Fin 3) : (SpatialTerm.zeta.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = 1 / D.q ^ 1 := m₀ J
    refine (value_zeta A A' O x y _).trans (hc (fun I => ?_) (lin D.zeta))
    rw [T,hx,h.zeta,hy]
    push_cast
    ring
  | lapse =>
    have T (J : Fin 0 → Fin 3) : (SpatialTerm.lapse.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = 1 / D.q ^ 1 := m₀ J
    refine (value_lapse A A' O x y _).trans (hc (fun I => ?_) (lin (D.g D.acc)))
    rw [T,hx,h.acc,hy]
    push_cast
    ring
  | kN' =>
    have T (J : Fin 1 → Fin 3) : (SpatialTerm.kN'.monomial).value (fun u v => D.g u v)
        (fun u i => D.g u (c i)) D.N D.N' J = D.g D.N' (c (J 0)) / D.q ^ 1 := m₁ .N' 1 J
    refine (value_kN' A A' O x y _).trans (hc (fun I => ?_) ((two D.k D.N' hN' 1).trans
      (by rw [pow_one]; rfl)))
    rw [T,hx,h.k,hy]
    push_cast
    ring

/-- **The table of Lemma `st:fd137-2:spatial-monomials`** at one point. The product `FM` is the sum
of the eleven contractions with their numerical factors. -/
theorem symbol_value (h : D.Arrays c A A' O) (hN : D.N = ∑ i, D.g D.N (c i) • c i)
    (hN' : D.N' = ∑ i, D.g D.N' (c i) • c i) (hX : D.X = ∑ i, D.g D.X (c i) • c i) {F : ℝ}
    {x : Slots 0} {y : Slots 1} (hx : ∀ J, x J = (F : ℂ))
    (hy : ∀ J, y J = (D.g D.X (c (J 0)) : ℂ)) :
    ((F * D.symbol : ℝ) : ℂ) = ∑ t : SpatialTerm, (t.coeff : ℂ) *
      t.value (t.monomial.value (fun u v => D.g u v) (fun u i => D.g u (c i)) D.N D.N')
        A A' O x y := by
  rw [D.symbol_eq,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [term_value h hN hN' hX hx hy t,← Complex.ofReal_mul]
  exact congrArg _ (mul_left_comm _ _ _)

end SpatialPoint
end Curvature.Aggregation.PreparedPair
