import Curvature.Connection.Classes.Uniform
import Curvature.Connection.Equations.LapseValues
import Curvature.Recovery.LapseWords
import Curvature.Recovery.Setting.Slab
import Curvature.Recovery.WordLinear

/-!
# The equation for `v = (d(Tn),Tq)` and the boost relation

`st:temporal-hierarchy:v-lemma`. The three entries `e_i(Tn)` and the nine entries `T q^j_i` satisfy
an elliptic equation in divergence form. Its source and its flux are the evaluations of lists of
products with Laurent coefficients in the lapse. The lists and the bound for the coefficients are
fixed before the slab. The boost entries of `T A₀` are recovered from `v`: along a word `W` the
difference `d_W(T a) - n⁻¹ d_W v_b` is a fixed linear combination of products of the two displayed
types, in which the derivatives have the total order `|W|`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

universe u v w

open Connection (Setting SourceList weight)
open Connection.Family (F₁ F₂)
open Connection.Words (part part_cons part_length)
open LapseWords (Term dW mem_terms order terms termValue)

/-- The indices of `v`: three boost entries and nine ordered rotation entries. -/
abbrev TemporalIndex := Fin 3 ⊕ Fin 3 × Fin 3

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The array `v = (v_b,(T q^j_i))` with `v_b = (e_i(Tn))` and `q^j_i = (A₀)^j_i`. -/
def temporalVector (p : M) : TemporalIndex → ℝ
  | .inl i => C.d (C.T (lapse I g t)) p i
  | .inr a => C.T (fun q => C.q q a.1 a.2) p

theorem temporalVector_smooth (z : TemporalIndex) :
    SmoothScalar I fun p => temporalVector C p z := by
  rcases z with i | a
  · exact ((C.metric.toSmoothMetric.smooth_lapse C.clock C.timelike).directional
      (C.smooth 0)).directional (C.smooth i.succ)
  · exact (C.smooth_A 0 a.1.succ a.2.succ).directional (C.smooth 0)

/-- The products in the boost relation. -/
inductive BoostTerm
  /-- `n⁻¹ (∏ d^{c_ν} a) d^h v_b` -/
  | lapse (x : Term) (V : List (Fin 3))
  /-- `d^c 𝒜 d^{c'} a` -/
  | quadratic (V : List (Fin 3)) (a : Fin 4 × Fin 4 × Fin 4) (V' : List (Fin 3)) (m : Fin 3)

/-- The conditions `k ≥ 1`, `∑ (c_ν + 1) + h = j`, and `c + c' = j`. -/
def BoostTerm.Admissible (j : ℕ) : BoostTerm → Prop
  | .lapse x V => x ≠ [] ∧ order x + V.length = j
  | .quadratic V _ V' _ => V.length + V'.length = j

/-- The value of a product for the boost index `i`. -/
def BoostTerm.value (i : Fin 3) (p : M) : BoostTerm → ℝ
  | .lapse x V => (Curvature.lapse I g t p)⁻¹ * termValue C x p *
      dW C V (fun q => temporalVector C q (.inl i)) p
  | .quadratic V a V' m => dW C V (fun q => C.A a.1 q a.2.1 a.2.2) p * dW C V' (C.a m) p

end Setting

/-! ### Subwords -/

theorem part_const {ι κ : Type*} [DecidableEq κ] (W : List ι) (μ : κ) :
    part W (fun _ => μ) μ = W := by
  induction W with
  | nil => rfl
  | cons i W ih =>
    have h : (fun _ : Fin (i :: W).length => μ) = (Fin.cons μ fun _ => μ : Fin (W.length+1) → κ) :=
      funext fun k => Fin.cases rfl (fun _ => rfl) k
    rw [h,part_cons,if_pos rfl,ih]

theorem part_empty {ι : Type*} (W : List ι) (σ : Fin W.length → Fin 2) (h : part W σ 0 = []) :
    σ = fun _ => 1 := by
  induction W with
  | nil => exact funext fun k => k.elim0
  | cons i W ih =>
    have hσ : σ = (Fin.cons (σ 0) (Fin.tail σ) : Fin (W.length+1) → Fin 2) :=
      (Fin.cons_self_tail (α := fun _ => Fin 2) σ).symm
    rw [hσ,part_cons] at h
    have h₀ : σ 0 = 1 := by
      by_contra hn
      have : σ 0 = 0 := by omega
      rw [if_pos this] at h
      exact List.cons_ne_nil _ _ h
    rw [if_neg (by rw [h₀]; decide)] at h
    rw [hσ,h₀,ih _ h]
    exact funext fun k => Fin.cases rfl (fun _ => rfl) k

/-! ### The boost relation -/

/-- The coefficients of the boost relation along the word `W`. -/
def boostCoefficients (W : List (Fin 3)) (i : Fin 3) : BoostTerm →₀ ℝ :=
  (∑ σ ∈ Finset.univ.erase (fun _ : Fin W.length => (1 : Fin 2)),
    ((terms (part W σ 0)).map fun x =>
      Finsupp.single (BoostTerm.lapse x (part W σ 1)) ((-1:ℝ) ^ x.length)).sum) +
  ∑ m, ∑ σ : Fin W.length → Fin 2,
    (Finsupp.single (.quadratic (part W σ 0) (i.succ,0,m.succ) (part W σ 1) m) (-1) +
      Finsupp.single (.quadratic (part W σ 0) (0,m.succ,i.succ) (part W σ 1) m) 1)

theorem boostCoefficients_admissible (W : List (Fin 3)) (i : Fin 3) :
    ∀ a ∈ (boostCoefficients W i).support, a.Admissible W.length := by
  have hl (σ : Fin W.length → Fin 2) :
      (part W σ 0).length + (part W σ 1).length = W.length := by
    rw [← part_length W σ,Fin.sum_univ_two]
  suffices h : boostCoefficients W i ∈
      Finsupp.supported ℝ ℝ {a : BoostTerm | a.Admissible W.length} from
    fun a ha => (Finsupp.mem_supported ℝ _).mp h ha
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun σ hσ => ?_)
    (Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun σ _ => Submodule.add_mem _
      (Finsupp.single_mem_supported ℝ _ (hl σ)) (Finsupp.single_mem_supported ℝ _ (hl σ)))
  refine list_sum_mem fun c hc => ?_
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  have hn : part W σ 0 ≠ [] := fun h => (Finset.mem_erase.mp hσ).1 (part_empty W σ h)
  refine Finsupp.single_mem_supported ℝ _ ⟨fun h => ?_,?_⟩
  · have := (mem_terms hx).2.2 hn
    rw [h] at this
    exact absurd this (by simp)
  · rw [(mem_terms hx).1,hl σ]

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- `T a_i = n⁻¹ e_i(Tn) + ∑_p R_i^p a_p`. -/
theorem boost_relation (i : Fin 3) (p : M) : C.T (C.a i) p =
    (lapse I g t p)⁻¹ * temporalVector C p (.inl i) + ∑ m, C.R i m p * C.a m p :=
  C.T_acceleration i p

/-- The boost relation along a word. The coefficients depend only on the word and the index. -/
theorem boost_words (W : List (Fin 3)) (i : Fin 3) (p : M) : dW C W (C.T (C.a i)) p -
    (lapse I g t p)⁻¹ * dW C W (fun q => temporalVector C q (.inl i)) p =
      (boostCoefficients W i).sum fun a b => b * a.value C i p := by
  have hv := temporalVector_smooth C (.inl i)
  have hn : SmoothScalar I fun q => (lapse I g t q)⁻¹ :=
    C.laurent_smooth ((C.mem_laurent_iff).mpr ⟨1,fun r => if r = -1 then 1 else 0,fun q => by
      simp [Finset.sum_ite_eq']⟩)
  have hA (a : Fin 4 × Fin 4 × Fin 4) : SmoothScalar I fun q => C.A a.1 q a.2.1 a.2.2 :=
    C.smooth_A a.1 a.2.1 a.2.2
  have hR (m : Fin 3) (q : M) : C.R i m q * C.a m q =
      -1 * (C.A i.succ q 0 m.succ * C.a m q) + C.A 0 q m.succ i.succ * C.a m q := by
    have h₀ : C.R i m q = -C.A i.succ q 0 m.succ + C.A 0 q m.succ i.succ := by
      rw [Setting.R,(FramedSlab.boost_signs C q i m).2.1]
      rfl
    rw [h₀]
    ring
  have h₁ : C.T (C.a i) = fun q => (lapse I g t q)⁻¹ * temporalVector C q (.inl i) +
      ∑ m, (-1 * (C.A i.succ q 0 m.succ * C.a m q) + C.A 0 q m.succ i.succ * C.a m q) :=
    funext fun q => (boost_relation C i q).trans (congrArg (_ + ·)
      (Finset.sum_congr rfl fun m _ => hR m q))
  have hq (a : Fin 4 × Fin 4 × Fin 4) (m : Fin 3) :
      SmoothScalar I fun q => C.A a.1 q a.2.1 a.2.2 * C.a m q := (hA a).mul (C.smooth_a m)
  have h₂ (m : Fin 3) : SmoothScalar I fun q =>
      -1 * (C.A i.succ q 0 m.succ * C.a m q) + C.A 0 q m.succ i.succ * C.a m q :=
    ((SmoothScalar.constant _).mul (hq (i.succ,0,m.succ) m)).add (hq (0,m.succ,i.succ) m)
  have h₃ (a : Fin 4 × Fin 4 × Fin 4) (m : Fin 3) :
      dW C W (fun q => C.A a.1 q a.2.1 a.2.2 * C.a m q) p =
        ∑ σ : Fin W.length → Fin 2, BoostTerm.value C i p
          (.quadratic (part W σ 0) a (part W σ 1) m) := dW_mul C W (hA a) (C.smooth_a m) p
  have h₄ : dW C W (fun q => (lapse I g t q)⁻¹ * temporalVector C q (.inl i)) p =
      (lapse I g t p)⁻¹ * dW C W (fun q => temporalVector C q (.inl i)) p +
      ∑ σ ∈ Finset.univ.erase (fun _ : Fin W.length => (1 : Fin 2)),
        ((terms (part W σ 0)).map fun x => (-1:ℝ) ^ x.length *
          BoostTerm.value C i p (.lapse x (part W σ 1))).sum := by
    rw [dW_mul C W hn hv p,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ : Fin W.length => (1 : Fin 2))]
    congr 1
    · have h₅ : part W (fun _ => (1 : Fin 2)) 0 = [] := by
        have h := part_length W fun _ => (1 : Fin 2)
        rw [Fin.sum_univ_two,part_const] at h
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [h₅,part_const]
      rfl
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have h₅ := LapseWords.lapse_words C (-1) (part W σ 0) p
      simp only [zpow_neg_one] at h₅
      refine (congrArg (· * _) h₅).trans ?_
      rw [← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      rw [BoostTerm.value]
      push_cast
      ring
  have h₆ : (boostCoefficients W i).sum (fun a b => b * a.value C i p) =
      Finsupp.linearCombination ℝ (fun a : BoostTerm => a.value C i p) (boostCoefficients W i) :=
    rfl
  rw [h₆,boostCoefficients,map_add,map_sum,map_sum,h₁,dW_add C W (hn.mul hv)
    (SmoothScalar.sum _ h₂) p,h₄,dW_sum C W _ h₂ p]
  have h₇ : ∑ m, dW C W (fun q => -1 * (C.A i.succ q 0 m.succ * C.a m q) +
      C.A 0 q m.succ i.succ * C.a m q) p = ∑ m, Finsupp.linearCombination ℝ
        (fun a : BoostTerm => a.value C i p) (∑ σ : Fin W.length → Fin 2,
          (Finsupp.single (.quadratic (part W σ 0) (i.succ,0,m.succ) (part W σ 1) m) (-1) +
            Finsupp.single (.quadratic (part W σ 0) (0,m.succ,i.succ) (part W σ 1) m) 1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    refine (dW_add C W ((SmoothScalar.constant _).mul (hq (i.succ,0,m.succ) m))
      (hq (0,m.succ,i.succ) m) p).trans ?_
    rw [dW_const_mul C W (-1) (hq (i.succ,0,m.succ) m) p]
    refine (congrArg₂ (fun x y => -1 * x + y) (h₃ (i.succ,0,m.succ) m)
      (h₃ (0,m.succ,i.succ) m)).trans ?_
    rw [map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single,smul_eq_mul,
      smul_eq_mul,one_mul]
  have h₈ : ∀ σ : Fin W.length → Fin 2, Finsupp.linearCombination ℝ
      (fun a : BoostTerm => a.value C i p) ((terms (part W σ 0)).map fun x =>
        Finsupp.single (BoostTerm.lapse x (part W σ 1)) ((-1:ℝ) ^ x.length)).sum =
      ((terms (part W σ 0)).map fun x => (-1:ℝ) ^ x.length *
        BoostTerm.value C i p (.lapse x (part W σ 1))).sum := fun σ => by
    rw [map_list_sum,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [Function.comp_apply,Finsupp.linearCombination_single,smul_eq_mul]
  rw [h₇,Finset.sum_congr rfl fun σ _ => h₈ σ]
  ring

/-- The rotational entries of `d_W(T A₀)` are entries of `d_W v`. -/
theorem rotation_words (W : List (Fin 3)) (j i : Fin 3) (p : M) :
    dW C W (C.T fun q => C.A 0 q j.succ i.succ) p =
      dW C W (fun q => temporalVector C q (.inr (j,i))) p := rfl

end Setting

/-- **Lemma** `st:temporal-hierarchy:v-lemma`. The constant, the lists and the coefficients are
fixed before the slab. The families are
`F₁ = dA₀(𝐑,TA) + (A,a)(dTA₀,𝒜 TA₀) + (dTn,𝒜²)(𝐑,(T,d)A,dA₀,𝒜²)` and
`F₂ = (A,a)(𝐑,(T,d)𝒜) + A₀(TA,𝐑) + 𝒜³`. -/
theorem temporal_vector : ∃ (K : ℝ) (G : TemporalIndex → SourceList F₁)
    (G₂ : TemporalIndex → Fin 3 → SourceList F₂), 1 ≤ K ∧ (∀ z, weight (G z) ≤ K) ∧
    (∀ z l, weight (G₂ z l) ≤ K) ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {J : Time.Interval} {P : J → Type*} [∀ s, TopologicalSpace (P s)]
      [∀ s, ChartedSpace Harmonic.X (P s)] [∀ s, IsManifold 𝓘(ℝ,Harmonic.X) ∞ (P s)]
      {j : ∀ s, P s → M}, FramedSlab C J P j →
      (∀ z, C.DivergenceForm (fun p => temporalVector C p z) (G z) (G₂ z)) ∧
      (∀ i p, C.T (C.a i) p = (lapse I g t p)⁻¹ * temporalVector C p (.inl i) +
        ∑ m, C.R i m p * C.a m p) ∧
      (∀ (W : List (Fin 3)) (i : Fin 3) (p : M), dW C W (C.T (C.a i)) p -
        (lapse I g t p)⁻¹ * dW C W (fun q => temporalVector C q (.inl i)) p =
          (boostCoefficients W i).sum fun a b => b * a.value C i p) ∧
      ∀ (W : List (Fin 3)) (j i : Fin 3) (p : M),
        dW C W (C.T fun q => C.A 0 q j.succ i.succ) p =
          dW C W (fun q => temporalVector C q (.inr (j,i))) p := by
  obtain ⟨K,G,G₂,N,N₂,hK,⟨h₁,h₂,h₃,h₄⟩,h⟩ := Connection.temporal_equations.{u,v,w}
  refine ⟨K,Sum.elim N fun a => G a.1 a.2,fun z l => Sum.elim (fun i => N₂ i l)
    (fun a => G₂ a.1 a.2 l) z,hK,?_,?_,?_⟩
  · rintro (i | a)
    exacts [h₃ i,h₁ a.1 a.2]
  · rintro (i | a) l
    exacts [h₄ i l,h₂ a.1 a.2 l]
  · intro E H M _ _ _ _ _ _ I _ g t C J P _ _ _ j hF
    obtain ⟨h₅,h₆,-⟩ := h C hF.vacuum hF.coulomb
    refine ⟨?_,boost_relation C,boost_words C,rotation_words C⟩
    rintro (i | a)
    exacts [h₆ i,h₅ a.1 a.2]

end Curvature.Recovery
