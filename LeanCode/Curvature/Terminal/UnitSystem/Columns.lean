import Curvature.Terminal.Conversion.Mixed
import Curvature.Terminal.Setting
import Curvature.Terminal.System.Monomials

/-!
# The columns of the first-order system

Step 1 of `st:terminal-all:elliptic-step`. A column is one of the nine
gradients `V_b = ∂_b g_{ij}` or one of the three fields `V_b = k_{bj}`.
Each has a divergence with the inverse metric and a curl, both equal to
one multiple of one curvature component plus products of degree two with
two factors. The same system holds for every ordered word of derivatives,
with products of degree `|I|+2` and at least two factors. The products
are expressions chosen before the fields.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Calculus.ProductDerivative (Index Field Word Component Factor Expression Data HasExpansion
  coefficient step ordered)
open RicciCoordinates (part axis Γ Q grad)

/-- The nine gradients and the three columns of the second form. -/
abbrev Column := Pair ⊕ Spatial

/-- The entries of a column. -/
def column : Column → Spatial → Component
  | .inl i, b => .metric b i.1 i.2
  | .inr l, b => .second b l

/-- The factor and the component of the curvature in the divergence. -/
def source : Column → ℝ × RIndex
  | .inl i => (-2,![i.1.succ,0,i.2.succ,0])
  | .inr _ => (0,fun _ => 0)

/-- The factor and the component of the curvature in the curl. -/
def rotation : Column → Spatial → Spatial → ℝ × RIndex
  | .inl _, _, _ => (0,fun _ => 0)
  | .inr l, a, b => (-1,![l.succ,0,a.succ,b.succ])

/-- The products in the divergence of a column. -/
def divergenceError : Column → Expression
  | .inl i => fun A K x => -2 * (∑ c, ∑ d, K x i.1 c * (A x)⁻¹ c d * K x d i.2) +
      2 * Q (A x)⁻¹ (grad A x) i.1 i.2
  | .inr l => fun A K x => ∑ a, ∑ b, (A x)⁻¹ a b *
      ((∑ p, Γ A p a b x * K x p l) + ∑ p, Γ A p a l x * K x b p)

/-- The products in the curl of a column. -/
def curlError : Column → Spatial → Spatial → Expression
  | .inl _, _, _ => 0
  | .inr l, a, b => fun A K x => (∑ p, Γ A p a l x * K x b p) - ∑ p, Γ A p b l x * K x a p

/-- The commutator of a derivative with the inverse metric. -/
def commutator (c : Column) (i : Index) (I : Word) : Expression := fun A K x =>
  ∑ a, ∑ b, part i (fun y => (A y)⁻¹ a b) x * part a (ordered I ((column c b).value A K)) x

/-- The products in the divergence of a derivative of a column. -/
def divergenceWord (c : Column) : Word → Expression
  | [] => divergenceError c
  | i::I => step i (divergenceWord c I) + -commutator c i I

/-- The products in the curl of a derivative of a column. -/
def curlWord (c : Column) (a b : Spatial) : Word → Expression
  | [] => curlError c a b
  | i::I => step i (curlWord c a b I)

section Expansions

variable {d N : ℕ} {u v : Expression}

theorem expansion_neg (h : HasExpansion d N u) : HasExpansion d N (-u) := by
  have h' := (HasExpansion.coefficient (MvPolynomial.C (-1))).mul h
  rw [zero_add,zero_add] at h'
  exact h'.congr fun _ _ _ => by simp [coefficient]

theorem expansion_scale (h : HasExpansion d N u) (a : ℝ) :
    HasExpansion d N (fun A K x => a * u A K x) := by
  have h' := (HasExpansion.coefficient (MvPolynomial.C a)).mul h
  rw [zero_add,zero_add] at h'
  exact h'.congr fun _ _ _ => by simp [coefficient]

/-- An entry of the inverse metric as a factor. -/
theorem expansion_inverse (h : HasExpansion d N u) (a b : Spatial) :
    HasExpansion d N (fun A K x => (A x)⁻¹ a b * u A K x) := by
  have h' := (HasExpansion.coefficient (MvPolynomial.X (a,b))).mul h
  rw [zero_add,zero_add] at h'
  exact h'.congr fun _ _ _ => by simp [coefficient]

theorem expansion_sum {ι : Type*} [Fintype ι] {U : ι → Expression}
    (h : ∀ i, HasExpansion d N (U i)) : HasExpansion d N (fun A K x => ∑ i, U i A K x) := by
  refine (HasExpansion.sum Finset.univ fun i _ => h i).congr fun _ _ _ => ?_
  simp only [Finset.sum_apply]

/-- An entry of the second form is one factor of degree one. -/
theorem second_factor (a b : Spatial) : HasExpansion 1 1 (fun _ K x => K x a b) :=
  HasExpansion.factor ⟨.second a b,[]⟩

theorem symbol_factor (i a b : Spatial) : HasExpansion 1 1 (fun A _ x => Γ A i a b x) := by
  obtain ⟨l,hl,he⟩ := System.symbol_products i a b
  exact hl.expansion.congr fun _ _ _ => (he _ _ _).symm

theorem quadratic_factor (a b : Spatial) :
    HasExpansion 2 2 (fun A _ x => Q (A x)⁻¹ (grad A x) a b) := by
  obtain ⟨l,hl,he⟩ := System.quadratic_products a b
  exact hl.expansion.congr fun _ _ _ => (he _ _ _).symm

theorem divergenceError_expansion (c : Column) : HasExpansion 2 2 (divergenceError c) := by
  cases c with
  | inl i =>
    have h₁ : HasExpansion 2 2 (fun A K x =>
        ∑ c, ∑ d, K x i.1 c * (A x)⁻¹ c d * K x d i.2) := by
      refine expansion_sum fun c => expansion_sum fun d => ?_
      refine ((second_factor i.1 c).mul (expansion_inverse (second_factor d i.2) c d)).congr ?_
      exact fun _ _ _ => mul_assoc _ _ _
    exact (expansion_scale h₁ (-2)).add (expansion_scale (quadratic_factor i.1 i.2) 2)
  | inr l =>
    refine expansion_sum fun a => expansion_sum fun b => expansion_inverse ?_ a b
    exact (expansion_sum fun p => (symbol_factor p a b).mul (second_factor p l)).add
      (expansion_sum fun p => (symbol_factor p a l).mul (second_factor b p))

theorem curlError_expansion (c : Column) (a b : Spatial) : HasExpansion 2 2 (curlError c a b) := by
  cases c with
  | inl i => exact .zero
  | inr l =>
    refine ((expansion_sum fun p => (symbol_factor p a l).mul (second_factor b p)).add
      (expansion_neg (expansion_sum fun p =>
        (symbol_factor p b l).mul (second_factor a p)))).congr ?_
    exact fun _ _ _ => sub_eq_add_neg _ _

theorem commutator_expansion (c : Column) (i : Index) (I : Word) :
    HasExpansion (I.length+3) 2 (commutator c i I) := by
  refine expansion_sum fun a => expansion_sum fun b => ?_
  have h₁ := Calculus.ProductDerivative.inverse_derivative [i] (List.cons_ne_nil _ _) a b
  have h₂ := HasExpansion.factor ⟨column c b,a::I⟩
  have h := h₁.mul h₂
  have hd : [i].length + Factor.degree ⟨column c b,a::I⟩ = I.length+3 := by
    simp only [Factor.degree,List.length_cons,List.length_nil]
    omega
  rw [hd] at h
  exact h

/-- Every product for a word `I` has degree `|I|+2` and two factors. -/
theorem divergenceWord_expansion (c : Column) (I : Word) :
    HasExpansion (I.length+2) 2 (divergenceWord c I) := by
  induction I with
  | nil => exact divergenceError_expansion c
  | cons i I ih => exact (ih.differentiate i).add (expansion_neg (commutator_expansion c i I))

theorem curlWord_expansion (c : Column) (a b : Spatial) (I : Word) :
    HasExpansion (I.length+2) 2 (curlWord c a b I) := by
  induction I with
  | nil => exact curlError_expansion c a b
  | cons i I ih => exact ih.differentiate i

end Expansions

/-- Smooth fields on an open set with the first-order system. -/
structure Fields (O : Set X) (A K : Field) (r : X → RIndex → ℝ) : Prop where
  data : Data O A K
  smooth : ∀ a, ContDiffOn ℝ ∞ (fun x => r x a) O
  divergence : ∀ x ∈ O, ∀ c, ∑ a, ∑ b, (A x)⁻¹ a b * part a ((column c b).value A K) x =
    (source c).1 * r x (source c).2 + divergenceError c A K x
  curl : ∀ x ∈ O, ∀ c a b,
    part a ((column c b).value A K) x - part b ((column c a).value A K) x =
      (rotation c a b).1 * r x (rotation c a b).2 + curlError c a b A K x

theorem ordered_smooth {O : Set X} {f : X → ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (I : Word) : ContDiffOn ℝ ∞ (ordered I f) O := by
  induction I with
  | nil => exact hf
  | cons i I ih =>
    exact (ih.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem ordered_diff {O : Set X} {f : X → ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (I : Word) {x : X} (hx : x ∈ O) : DifferentiableAt ℝ (ordered I f) x :=
  ((ordered_smooth hO hf I).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)

/-- Two outer derivatives of a smooth function commute. -/
theorem ordered_swap {O : Set X} {f : X → ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (a i : Index) (I : Word) {x : X} (hx : x ∈ O) :
    part i (part a (ordered I f)) x = part a (part i (ordered I f)) x := by
  have hs : ContDiffOn ℝ (I.length+2 : ℕ) f O :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  exact Sobolev.directional_perm hO hs (vs := axis i::axis a::I.map axis)
    (ws := axis a::axis i::I.map axis) (by simp) (List.Perm.swap _ _ _) hx

theorem part_products {ι : Type*} [Fintype ι] {f g : ι → X → ℝ} {x : X}
    (hf : ∀ a, DifferentiableAt ℝ (f a) x) (hg : ∀ a, DifferentiableAt ℝ (g a) x) (i : Index) :
    part i (fun y => ∑ a, f a y * g a y) x =
      ∑ a, (part i (f a) x * g a x + f a x * part i (g a) x) := by
  have h (a : ι) : HasFDerivAt (fun y => f a y * g a y)
      (f a x • fderiv ℝ (g a) x + g a x • fderiv ℝ (f a) x) x :=
    (hf a).hasFDerivAt.mul (hg a).hasFDerivAt
  rw [part,(HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => h a).fderiv,sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [add_apply,smul_apply,smul_eq_mul,part]
  ring

theorem part_scale {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) (a : ℝ) (i : Index) :
    part i (fun y => a * f y) x = a * part i f x := by
  rw [part,(hf.hasFDerivAt.const_mul a).fderiv]
  rfl

namespace Fields

variable {O : Set X} {A K : Field} {r : X → RIndex → ℝ} (h : Fields O A K r)
include h

theorem column_smooth (c : Column) (b : Spatial) :
    ContDiffOn ℝ ∞ ((column c b).value A K) O := h.data.factor_smooth ⟨column c b,[]⟩

/-- The divergence of every ordered derivative of a column. -/
theorem divergence_word (c : Column) (I : Word) {x : X} (hx : x ∈ O) :
    ∑ a, ∑ b, (A x)⁻¹ a b * part a (ordered I ((column c b).value A K)) x =
      (source c).1 * ordered I (fun y => r y (source c).2) x + divergenceWord c I A K x := by
  induction I generalizing x with
  | nil => exact h.divergence x hx c
  | cons i I ih =>
    have hO := h.data.openSet
    have hn := hO.mem_nhds hx
    have he : (fun y => ∑ p : Pair, (A y)⁻¹ p.1 p.2 *
        part p.1 (ordered I ((column c p.2).value A K)) y) =ᶠ[𝓝 x]
        (fun y => (source c).1 * ordered I (fun y => r y (source c).2) y) +
          divergenceWord c I A K := by
      filter_upwards [hn] with y hy
      rw [Fintype.sum_prod_type]
      exact ih hy
    have hi (p : Pair) : DifferentiableAt ℝ (fun y => (A y)⁻¹ p.1 p.2) x :=
      ((RicciCoordinates.coord_regular h.data.inverse p.1 p.2).contDiffAt hn).differentiableAt
        (by simp)
    have hv (p : Pair) :=
      ordered_diff hO (h.column_smooth c p.2) (p.1::I) hx
    have hr := ordered_diff hO (h.smooth (source c).2) I hx
    have hq := (((divergenceWord_expansion c I).smooth h.data).contDiffAt hn).differentiableAt
      (by simp)
    have hd := part_products hi hv i
    change part i (fun y => ∑ p : Pair, (A y)⁻¹ p.1 p.2 *
        part p.1 (ordered I ((column c p.2).value A K)) y) x = _ at hd
    rw [part,he.fderiv_eq] at hd
    have hs := (Calculus.ProductDerivative.part_add (hr.const_mul (source c).1) hq i).symm.trans hd
    rw [part_scale hr,Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
    change _ = (∑ a, ∑ b, part i (fun y => (A y)⁻¹ a b) x *
        part a (ordered I ((column c b).value A K)) x) +
      ∑ a, ∑ b, (A x)⁻¹ a b * part i (ordered (a::I) ((column c b).value A K)) x at hs
    have hw : ∑ a, ∑ b, (A x)⁻¹ a b * part a (ordered (i::I) ((column c b).value A K)) x =
        ∑ a, ∑ b, (A x)⁻¹ a b * part i (ordered (a::I) ((column c b).value A K)) x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        congrArg _ (ordered_swap hO (h.column_smooth c b) i a I hx)
    rw [hw]
    change _ = (source c).1 * part i (ordered I fun y => r y (source c).2) x +
      (part i (divergenceWord c I A K) x + -commutator c i I A K x)
    unfold commutator
    linear_combination -hs

/-- The curl of every ordered derivative of a column. -/
theorem curl_word (c : Column) (a b : Spatial) (I : Word) {x : X} (hx : x ∈ O) :
    part a (ordered I ((column c b).value A K)) x - part b (ordered I ((column c a).value A K)) x =
      (rotation c a b).1 * ordered I (fun y => r y (rotation c a b).2) x +
        curlWord c a b I A K x := by
  induction I generalizing x with
  | nil => exact h.curl x hx c a b
  | cons i I ih =>
    have hO := h.data.openSet
    have hn := hO.mem_nhds hx
    have he : part a (ordered I ((column c b).value A K)) +
        (fun y => -1 * part b (ordered I ((column c a).value A K)) y) =ᶠ[𝓝 x]
        (fun y => (rotation c a b).1 * ordered I (fun y => r y (rotation c a b).2) y) +
          curlWord c a b I A K := by
      filter_upwards [hn] with y hy
      refine Eq.trans ?_ (ih hy)
      simp only [Pi.add_apply]
      ring
    have h₁ := ordered_diff hO (h.column_smooth c b) (a::I) hx
    have h₂ := ordered_diff hO (h.column_smooth c a) (b::I) hx
    have hr := ordered_diff hO (h.smooth (rotation c a b).2) I hx
    have hq := (((curlWord_expansion c a b I).smooth h.data).contDiffAt hn).differentiableAt
      (by simp)
    have hd := Calculus.ProductDerivative.part_add h₁ (h₂.const_mul (-1)) i
    change part i (part a (ordered I ((column c b).value A K)) +
        (fun y => -1 * part b (ordered I ((column c a).value A K)) y)) x = _ at hd
    rw [part,he.fderiv_eq] at hd
    have hs := (Calculus.ProductDerivative.part_add
      (hr.const_mul (rotation c a b).1) hq i).symm.trans hd
    rw [part_scale hr,part_scale h₂] at hs
    have e₁ := ordered_swap hO (h.column_smooth c b) i a I hx
    have e₂ := ordered_swap hO (h.column_smooth c a) i b I hx
    change part a (part i (ordered I ((column c b).value A K))) x -
      part b (part i (ordered I ((column c a).value A K))) x =
        (rotation c a b).1 * part i (ordered I fun y => r y (rotation c a b).2) x +
          part i (curlWord c a b I A K) x
    rw [e₁,e₂]
    change _ = part i (part a (ordered I ((column c b).value A K))) x +
      -1 * part i (part b (ordered I ((column c a).value A K))) x at hs
    linear_combination -hs

end Fields

end Curvature.Terminal.UnitSystem
