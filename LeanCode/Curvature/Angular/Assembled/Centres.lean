import Curvature.Angular.Assembled.Normals
import Curvature.Angular.Assembled.Series

/-!
# Expansion of normal monomials at two centres

Main step of Lemma `st:a17-oriented-gram:coefficients` in frame components. The normals are the
centre normals moved by the increments. The half square of the normalized difference and `1+s`
are constants times small perturbations of one, so their reciprocals are absolutely convergent
series. Products and contractions preserve such series.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Angular.Assembled

variable {X : Type*} [MeasurableSpace X] {n n' : X → Fin 3 → ℝ} {K θ l R : ℝ}

/-- A centre array moved by an increment at the scale `l`. -/
def moved (a : Fin 3 → ℝ) (l : ℝ) (w : Fin 3 → ℝ) (i : Fin 3) : ℝ := a i + l⁻¹ * w i

/-- The perturbation of the half square caused by two increments. -/
def change (θ l : ℝ) (a a' : Fin 3 → ℝ) (z : Increments) : ℝ :=
  ∑ i, (θ⁻¹ * (a i - a' i) * ((l * θ)⁻¹ * z.1 i + -(l * θ)⁻¹ * z.2 i) +
    2⁻¹ * ((l * θ)⁻¹ * z.1 i + -(l * θ)⁻¹ * z.2 i) ^ 2)

theorem halfSquare_moved (a a' : Fin 3 → ℝ) (z : Increments) :
    halfSquare θ (moved a l z.1) (moved a' l z.2) = halfSquare θ a a' + change θ l a a' z := by
  simp only [halfSquare,moved,change,Fin.sum_univ_three,mul_inv]
  ring

theorem entry_le {v : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, v i ^ 2 ≤ c ^ 2) (i : Fin 3) :
    |v i| ≤ c :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (fun i _ => sq_nonneg (v i))
    (Finset.mem_univ i)).trans h) hc

/-- Two Borel unit fields whose distance is comparable with `θ` and whose scalar product is
nonnegative. The allowed increments have size `R` at the scale `l`, and `R/(lθ)` is small. -/
structure Centres (n n' : X → Fin 3 → ℝ) (K θ l R : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : 0 < θ
  le_two : θ ≤ 2
  scale : 0 < l
  radius : 0 < R
  margin : 6 * (R / (l * θ)) ≤ (100 * K ^ 3)⁻¹
  measurable : ∀ i, Measurable fun x => n x i
  measurable' : ∀ i, Measurable fun x => n' x i
  unit : ∀ x, ∑ i, n x i ^ 2 = 1
  unit' : ∀ x, ∑ i, n' x i ^ 2 = 1
  lower : ∀ x, (K⁻¹ * θ) ^ 2 ≤ ∑ i, (n x i - n' x i) ^ 2
  upper : ∀ x, ∑ i, (n x i - n' x i) ^ 2 ≤ (K * θ) ^ 2
  sign : ∀ x, 0 ≤ ∑ i, n x i * n' x i

local notation "ε₀" => R / (l * θ)
local notation "δ₀" => 6 * K * (R / (l * θ)) + 6 * (R / (l * θ)) ^ 2

namespace Centres
variable (h : Centres n n' K θ l R)
include h

theorem numbers : 0 < ε₀ ∧ ε₀ ≤ 1 / 600 ∧ 0 ≤ δ₀ ∧ K ^ 2 * δ₀ ≤ 1 / 32 ∧ δ₀ ≤ 1 / 32 := by
  have hK := h.one_le
  have he : 0 < ε₀ := div_pos h.radius (mul_pos h.scale h.pos)
  have h₃ : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have h₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h₂₃ : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have hm : 6 * ε₀ * (100 * K ^ 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h.margin (by positivity : 0 ≤ 100 * K ^ 3)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  generalize ε₀ = e at *
  have h₁ : e ≤ 1 / 600 := by nlinarith
  have hd : 0 ≤ 6 * K * e + 6 * e ^ 2 := by positivity
  have h₄ : K ^ 2 * e ^ 2 ≤ K ^ 3 * e * (1 / 600) :=
    calc _ ≤ K ^ 3 * e ^ 2 := by gcongr
      _ = K ^ 3 * e * e := by ring
      _ ≤ _ := by gcongr
  have h₅ : K ^ 2 * (6 * K * e + 6 * e ^ 2) ≤ 1 / 32 := by nlinarith
  exact ⟨he,h₁,hd,h₅,by nlinarith⟩

theorem first (i : Fin 3) : Expands R (fun x z => moved (n x) l z.1 i) (1 + 2 * ε₀) := by
  have hl := h.scale
  have hθ := h.pos
  refine ((Expands.const (h.measurable i) zero_le_one fun x => entry_le zero_le_one
    ((h.unit x).trans (one_pow 2).symm).le i).add
      ((Expands.first h.radius.le i).smul l⁻¹)).mono ?_
  have he : |l⁻¹| * R = θ * ε₀ := by rw [abs_of_pos (inv_pos.mpr hl)]; field_simp
  rw [he]
  nlinarith [h.numbers.1,h.le_two]

theorem second (i : Fin 3) : Expands R (fun x z => moved (n' x) l z.2 i) (1 + 2 * ε₀) := by
  have hl := h.scale
  have hθ := h.pos
  refine ((Expands.const (h.measurable' i) zero_le_one fun x => entry_le zero_le_one
    ((h.unit' x).trans (one_pow 2).symm).le i).add
      ((Expands.second h.radius.le i).smul l⁻¹)).mono ?_
  have he : |l⁻¹| * R = θ * ε₀ := by rw [abs_of_pos (inv_pos.mpr hl)]; field_simp
  rw [he]
  nlinarith [h.numbers.1,h.le_two]

theorem step (i : Fin 3) :
    Expands R (fun (_ : X) z => (l * θ)⁻¹ * z.1 i + -(l * θ)⁻¹ * z.2 i) (2 * ε₀) := by
  refine (((Expands.first h.radius.le i).smul (l * θ)⁻¹).add
    ((Expands.second h.radius.le i).smul (-(l * θ)⁻¹))).mono (le_of_eq ?_)
  rw [abs_neg,abs_of_pos (inv_pos.mpr (mul_pos h.scale h.pos))]
  ring

theorem gap (i : Fin 3) : Expands R (fun x _ => θ⁻¹ * (n x i - n' x i)) K := by
  have hK : 0 ≤ K := zero_le_one.trans h.one_le
  refine Expands.const (((h.measurable i).sub (h.measurable' i)).const_mul _) hK fun x => ?_
  have he := entry_le (mul_nonneg hK h.pos.le) (h.upper x) i
  rw [abs_mul,abs_of_pos (inv_pos.mpr h.pos),inv_mul_le_iff₀ h.pos,mul_comm θ]
  exact he

theorem slope (i : Fin 3) : Expands R
    (fun x z => θ⁻¹ * (moved (n x) l z.1 i - moved (n' x) l z.2 i)) (K + 2 * ε₀) :=
  ((h.gap i).add (h.step i)).congr fun x z _ => by simp only [moved,mul_inv]; ring

theorem change : Expands R (fun x z => change θ l (n x) (n' x) z) δ₀ := by
  refine (Expands.sum fun i => ((h.gap i).mul (h.step i)).add
    (((h.step i).pow 2).smul 2⁻¹)).mono (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  push_cast
  ring

theorem base (x : X) : (2 * K ^ 2)⁻¹ ≤ halfSquare θ (n x) (n' x) ∧
    halfSquare θ (n x) (n' x) ≤ K ^ 2 / 2 ∧ 0 ≤ θ ^ 2 * halfSquare θ (n x) (n' x) ∧
    θ ^ 2 * halfSquare θ (n x) (n' x) ≤ 1 := by
  have hθ := h.pos
  have hK : 0 < K := zero_lt_one.trans_le h.one_le
  have he : halfSquare θ (n x) (n' x) = (∑ i, (n x i - n' x i) ^ 2) / (2 * θ ^ 2) := by
    simp only [halfSquare,mul_pow,← Finset.mul_sum]
    field_simp
  have h₁ : (2 * K ^ 2)⁻¹ ≤ halfSquare θ (n x) (n' x) := by
    rw [he,le_div_iff₀ (by positivity)]
    refine le_of_eq_of_le ?_ (h.lower x)
    field_simp
  refine ⟨h₁,?_,mul_nonneg (sq_nonneg _) ((by positivity : 0 ≤ (2 * K ^ 2)⁻¹).trans h₁),?_⟩
  · rw [he,div_le_iff₀ (by positivity)]
    exact (h.upper x).trans_eq (by ring)
  · rw [halfSquare_unit hθ.ne' (h.unit x) (h.unit' x)]
    linarith [h.sign x]

theorem base_measurable : Measurable fun x => halfSquare θ (n x) (n' x) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    (((h.measurable i).sub (h.measurable' i)).const_mul _).pow_const 2).div_const 2

theorem half : Expands R (fun x z => halfSquare θ (moved (n x) l z.1) (moved (n' x) l z.2))
    (K ^ 2) := by
  have hK : 1 ≤ K ^ 2 := one_le_pow₀ h.one_le
  refine (((Expands.const h.base_measurable (by positivity : 0 ≤ K ^ 2 / 2) fun x => ?_).add
    h.change).mono ?_).congr fun x z _ => (halfSquare_moved _ _ _).symm
  · have hb := h.base x
    rw [abs_of_nonneg ((by positivity : 0 ≤ (2 * K ^ 2)⁻¹).trans hb.1)]
    exact hb.2.1
  · linarith [h.numbers.2.2.2.2]

theorem half_inv : Expands R
    (fun x z => (halfSquare θ (moved (n x) l z.1) (moved (n' x) l z.2))⁻¹) (8 * K ^ 2 / 3) := by
  have hK : 0 < K ^ 2 := pow_pos (zero_lt_one.trans_le h.one_le) 2
  have hp (x : X) : 0 < halfSquare θ (n x) (n' x) :=
    (by positivity : 0 < (2 * K ^ 2)⁻¹).trans_le (h.base x).1
  have hc : Expands R (fun x _ => (halfSquare θ (n x) (n' x))⁻¹) (2 * K ^ 2) :=
    Expands.const h.base_measurable.inv (by positivity) fun x => by
      rw [abs_of_pos (inv_pos.mpr (hp x))]
      exact inv_le_of_inv_le₀ (by positivity) (h.base x).1
  have hs : 2 * K ^ 2 * δ₀ ≤ 1 / 4 := by linarith [h.numbers.2.2.2.1]
  refine ((hc.mul ((hc.mul h.change).inv (by linarith))).mono ?_).congr fun x z _ => ?_
  · have : (1 - 2 * K ^ 2 * δ₀)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  · rw [halfSquare_moved,← mul_inv]
    congr 1
    field_simp [(hp x).ne']

theorem complement : Expands R
    (fun x z => 2 - θ ^ 2 * halfSquare θ (moved (n x) l z.1) (moved (n' x) l z.2)) (17 / 8) := by
  refine (((Expands.const (a := fun x => 2 - θ ^ 2 * halfSquare θ (n x) (n' x))
    ((h.base_measurable.const_mul _).const_sub 2) zero_le_two fun x => ?_).add
      (h.change.smul (-θ ^ 2))).mono ?_).congr fun x z _ => ?_
  · rw [abs_le]
    constructor <;> linarith [(h.base x).2.2]
  · rw [abs_neg,abs_of_nonneg (sq_nonneg θ)]
    nlinarith [h.numbers.2.2,h.pos,h.le_two]
  · rw [halfSquare_moved]
    ring

theorem complement_inv : Expands R
    (fun x z => (2 - θ ^ 2 * halfSquare θ (moved (n x) l z.1) (moved (n' x) l z.2))⁻¹)
    (4 / 3) := by
  have hp (x : X) : 1 ≤ 2 - θ ^ 2 * halfSquare θ (n x) (n' x) := by linarith [(h.base x).2.2.2]
  have hc : Expands R (fun x _ => (2 - θ ^ 2 * halfSquare θ (n x) (n' x))⁻¹) 1 :=
    Expands.const ((h.base_measurable.const_mul _).const_sub 2).inv zero_le_one fun x => by
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hp x)))]
      exact inv_le_one_of_one_le₀ (hp x)
  have hs : |-θ ^ 2| * (1 * δ₀) ≤ 1 / 4 := by
    rw [abs_neg,abs_of_nonneg (sq_nonneg θ)]
    nlinarith [h.numbers.2.2,h.pos,h.le_two]
  refine ((hc.mul (((hc.mul h.change).smul (-θ ^ 2)).inv (by linarith))).mono ?_).congr
    fun x z _ => ?_
  · rw [one_mul,inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · have := (zero_lt_one.trans_le (hp x)).ne'
    rw [halfSquare_moved,← mul_inv]
    congr 1
    field_simp
    ring

/-- The half square and `1+s` are positive on all allowed increments. -/
theorem positive (x : X) {z : Increments} (hz : z ∈ box R) :
    0 < halfSquare θ (moved (n x) l z.1) (moved (n' x) l z.2) ∧
    0 < 2 - θ ^ 2 * halfSquare θ (moved (n x) l z.1) (moved (n' x) l z.2) := by
  have hc := abs_le.mp (h.change.abs_le x hz)
  have hb := h.base x
  have hK : 1 ≤ K ^ 2 := one_le_pow₀ h.one_le
  have hn := h.numbers.2.2
  rw [halfSquare_moved]
  constructor
  · have hd : δ₀ < (2 * K ^ 2)⁻¹ := by
      rw [← one_div,lt_div_iff₀ (by positivity)]
      linarith
    linarith
  · nlinarith [h.pos,h.le_two]

/-- Every component of a normalized vector has size at most `C_K/3`. -/
theorem vector (i : Fin 3) (f : PairVector) :
    Expands R (fun x z => f.scaled θ (moved (n x) l z.1) (moved (n' x) l z.2) i)
      (20 * (1 + K) ^ 2 / 3) := by
  have hK := h.one_le
  have hn := h.numbers
  have hd (M : X → Increments → ℝ) (hM : Expands R M (1 + 2 * ε₀)) :
      Expands R (fun x z => θ * (halfSquare θ (moved (n x) l z.1) (moved (n' x) l z.2) * M x z))
        (4 * K ^ 2) := by
    refine ((h.half.mul hM).smul θ).mono ?_
    rw [abs_of_pos h.pos]
    calc θ * (K ^ 2 * (1 + 2 * ε₀)) ≤ 2 * (K ^ 2 * 2) := by
          have := h.le_two
          have := hn.1
          gcongr
          linarith [hn.2.1]
      _ = _ := by ring
  cases f with
  | D => exact (h.slope i).mono (by nlinarith)
  | U => exact ((h.slope i).add (hd _ (h.second i))).mono (by nlinarith)
  | V =>
    refine (((h.slope i).smul (-1)).add (hd _ (h.first i))).mono ?_
    rw [abs_neg,abs_one]
    nlinarith
  | N => exact (h.first i).mono (by nlinarith)
  | N' => exact (h.second i).mono (by nlinarith)
  | W => exact ((h.first i).add (h.second i)).mono (by nlinarith)

theorem scalar (f : PairScalar) :
    Expands R (fun x z => f.scaled θ (moved (n x) l z.1) (moved (n' x) l z.2))
      (20 * (1 + K) ^ 2) := by
  have hK := h.one_le
  have ht : θ ^ 2 ≤ 4 := by nlinarith [h.pos,h.le_two]
  have hq : θ ^ 2 * K ^ 2 ≤ 4 * K ^ 2 := by gcongr
  cases f with
  | s =>
    refine ((Expands.const (a := fun _ => -1) measurable_const zero_le_one fun _ => ?_).add
      h.complement).mono (by nlinarith)
    rw [abs_neg,abs_one]
  | oneAdd => exact h.complement.mono (by nlinarith)
  | q =>
    refine (h.half.smul (-θ ^ 2)).mono ?_
    rw [abs_neg,abs_of_nonneg (sq_nonneg θ)]
    nlinarith
  | h =>
    refine ((h.half.smul (θ ^ 2)).mul h.complement).mono ?_
    rw [abs_of_nonneg (sq_nonneg θ)]
    nlinarith

/-- The size of one component of a normalized monomial. -/
theorem monomial {o : ℕ} (T : NormalMonomial o) (J : Fin o → Fin 3) :
    Expands R (fun x z => T.scaled θ (moved (n x) l z.1) (moved (n' x) l z.2) J)
      ((20 * (1 + K) ^ 2) ^ T.scalars.length *
        (3 * (20 * (1 + K) ^ 2 / 3) ^ 2) ^ T.pairs.length * (20 * (1 + K) ^ 2 / 3) ^ o *
        (1 * (8 * K ^ 2 / 3) ^ (T.a + T.b) * (4 / 3) ^ T.b)) := by
  have hp (p : PairVector × PairVector) : Expands R (fun x z => ∑ i,
      p.1.scaled θ (moved (n x) l z.1) (moved (n' x) l z.2) i *
        p.2.scaled θ (moved (n x) l z.1) (moved (n' x) l z.2) i)
      (3 * (20 * (1 + K) ^ 2 / 3) ^ 2) := by
    refine (Expands.sum fun i => (h.vector i p.1).mul (h.vector i p.2)).mono (le_of_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  refine (((Expands.list_prod h.scalar T.scalars).mul (Expands.list_prod hp T.pairs)).mul
    (Expands.fin_prod fun a => h.vector (J a) (T.slots a))).mul
      (((Expands.const (a := fun _ => (-1) ^ T.a) measurable_const zero_le_one fun _ => ?_).mul
        (h.half_inv.pow (T.a + T.b))).mul (h.complement_inv.pow T.b))
  rw [abs_pow,abs_neg,abs_one,one_pow]

/-- The tensor coefficients of a normalized monomial. -/
theorem expansion {o : ℕ} (T : NormalMonomial o) :
    ∃ c : ∀ k l : ℕ, X → (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ,
      (∀ k l J I I', Measurable fun x => c k l x J I I') ∧
      ∑' p : ℕ × ℕ, coefficientSize (c p.1 p.2) * ENNReal.ofReal R ^ (p.1 + p.2) ≤
        ENNReal.ofReal (T.bound K) ∧
      ∀ x J, ∀ z ∈ box R, HasSum (fun p : ℕ × ℕ => contract (c p.1 p.2 x J) z)
        (T.scaled θ (moved (n x) l z.1) (moved (n' x) l z.2) J) := by
  obtain ⟨c,hm,hs,hF⟩ := collect h.radius (h.monomial T)
  refine ⟨c,hm,hs.trans (ENNReal.ofReal_le_ofReal ?_),hF⟩
  have hK : 0 ≤ (20 * (1 + K) ^ 2) := by positivity
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,NormalMonomial.bound,T.small_add_large]
  push_cast
  generalize 20 * (1 + K) ^ 2 = C at *
  have h₁ : (3 * (C / 3) ^ 2) ^ T.pairs.length ≤ C ^ (2 * T.pairs.length) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg C]) _
  have h₂ : (3:ℝ) ^ o * (C / 3) ^ o = C ^ o := by
    rw [← mul_pow]
    congr 1
    ring
  calc _ = C ^ T.scalars.length * (3 * (C / 3) ^ 2) ^ T.pairs.length * (3 ^ o * (C / 3) ^ o) *
        ((8 * K ^ 2 / 3) ^ (T.a + T.b) * (4 / 3) ^ T.b) := by ring
    _ ≤ C ^ T.scalars.length * C ^ (2 * T.pairs.length) * (3 ^ o * (C / 3) ^ o) *
        ((8 * K ^ 2 / 3) ^ (T.a + T.b) * (4 / 3) ^ T.b) := by gcongr
    _ = _ := by rw [h₂]; ring

end Centres
end Curvature.Angular.Assembled
