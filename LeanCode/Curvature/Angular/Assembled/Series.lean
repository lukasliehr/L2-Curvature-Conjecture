import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Absolutely convergent tensor series in two increments

Tool for Lemma `st:a17-oriented-gram:coefficients`. A function of a point and two increments is
expanded into words of components of the increments, with Borel coefficients and a weighted sum of
their suprema. Such functions are stable under countable sums, products and reciprocals of small
perturbations. At the end the words are collected into tensor coefficients of each bidegree, which
replaces the stabilization of finite lists.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Angular.Assembled

/-- The frame components of two increments. -/
abbrev Increments := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- A word of frame directions for each of the two increments. -/
abbrev Word := List (Fin 3) × List (Fin 3)

/-- The product of the components of the increments along a word. -/
def Word.eval (w : Word) (z : Increments) : ℝ := (w.1.map z.1).prod * (w.2.map z.2).prod

/-- The total degree of a word. -/
def Word.degree (w : Word) : ℕ := w.1.length + w.2.length

/-- Increments with components of size at most `R`. -/
def box (R : ℝ) : Set Increments := {z | (∀ i, |z.1 i| ≤ R) ∧ ∀ i, |z.2 i| ≤ R}

variable {X : Type*} [MeasurableSpace X] {R C C' : ℝ} {F G : X → Increments → ℝ}

/-- `F` is an absolutely convergent series of words with Borel coefficients on the increments of
size at most `R`. The sum of the suprema of the coefficients, weighted with the powers of `R`, is
at most `C`. -/
def Expands (R : ℝ) (F : X → Increments → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ (ι : Type) (_ : Countable ι) (c : ι → X → ℝ) (d : ι → Word),
    (∀ i, Measurable (c i)) ∧
    ∑' i, (⨆ x, ‖c i x‖ₑ) * ENNReal.ofReal R ^ (d i).degree ≤ ENNReal.ofReal C ∧
    ∀ x, ∀ z ∈ box R, HasSum (fun i => c i x * (d i).eval z) (F x z)

theorem list_le {v : Fin 3 → ℝ} (h : ∀ i, |v i| ≤ R) (l : List (Fin 3)) :
    ‖(l.map v).prod‖ₑ ≤ ENNReal.ofReal R ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,enorm_mul,List.length_cons,pow_succ',Real.enorm_eq_ofReal_abs]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h i)) ih

omit [MeasurableSpace X] in
theorem term_le {z : Increments} (hz : z ∈ box R) (c : X → ℝ) (w : Word) (x : X) :
    ‖c x * w.eval z‖ₑ ≤ (⨆ x, ‖c x‖ₑ) * ENNReal.ofReal R ^ w.degree := by
  rw [Word.eval,enorm_mul,enorm_mul,Word.degree,pow_add]
  exact mul_le_mul' (le_iSup (fun x => ‖c x‖ₑ) x) (mul_le_mul' (list_le hz.1 _) (list_le hz.2 _))

namespace Expands

theorem mono (h : Expands R F C) (hC : C ≤ C') : Expands R F C' :=
  let ⟨h₀,ι,hι,c,d,hm,hs,hF⟩ := h
  ⟨h₀.trans hC,ι,hι,c,d,hm,hs.trans (ENNReal.ofReal_le_ofReal hC),hF⟩

theorem congr (h : Expands R F C) (hG : ∀ x, ∀ z ∈ box R, F x z = G x z) : Expands R G C :=
  let ⟨h₀,ι,hι,c,d,hm,hs,hF⟩ := h
  ⟨h₀,ι,hι,c,d,hm,hs,fun x z hz => hG x z hz ▸ hF x z hz⟩

/-- The weighted size bounds the values. -/
theorem abs_le (h : Expands R F C) (x : X) {z : Increments} (hz : z ∈ box R) : |F x z| ≤ C := by
  obtain ⟨h₀,ι,hι,c,d,hm,hs,hF⟩ := h
  rw [← ENNReal.ofReal_le_ofReal_iff h₀,← Real.enorm_eq_ofReal_abs,← (hF x z hz).tsum_eq]
  exact enorm_tsum_le_tsum_enorm.trans
    ((ENNReal.tsum_le_tsum fun i => term_le hz (c i) (d i) x).trans hs)

theorem const {a : X → ℝ} (ha : Measurable a) (hC : 0 ≤ C) (hb : ∀ x, |a x| ≤ C) :
    Expands R (fun x _ => a x) C := by
  refine ⟨hC,Unit,inferInstance,fun _ => a,fun _ => ([],[]),fun _ => ha,?_,fun x z _ => ?_⟩
  · simp only [Word.degree,List.length_nil,add_zero,pow_zero,mul_one,tsum_fintype,
      Finset.univ_unique,Finset.sum_singleton]
    exact iSup_le fun x => Real.enorm_eq_ofReal_abs _ ▸ ENNReal.ofReal_le_ofReal (hb x)
  · simp [Word.eval]

theorem one : Expands R (fun (_ : X) _ => 1) 1 :=
  const (a := fun _ => 1) measurable_const zero_le_one fun _ => abs_one.le

theorem first (hR : 0 ≤ R) (i : Fin 3) : Expands R (fun (_ : X) z => z.1 i) R := by
  refine ⟨hR,Unit,inferInstance,fun _ _ => 1,fun _ => ([i],[]),fun _ => measurable_const,?_,
    fun x z _ => ?_⟩
  · simp only [Word.degree,List.length_nil,add_zero,List.length_singleton,pow_one,tsum_fintype,
      Finset.univ_unique,Finset.sum_singleton]
    exact (mul_le_mul' (iSup_le fun _ => by simp) le_rfl).trans (one_mul _).le
  · simp [Word.eval]

theorem second (hR : 0 ≤ R) (i : Fin 3) : Expands R (fun (_ : X) z => z.2 i) R := by
  refine ⟨hR,Unit,inferInstance,fun _ _ => 1,fun _ => ([],[i]),fun _ => measurable_const,?_,
    fun x z _ => ?_⟩
  · simp only [Word.degree,List.length_nil,zero_add,List.length_singleton,pow_one,tsum_fintype,
      Finset.univ_unique,Finset.sum_singleton]
    exact (mul_le_mul' (iSup_le fun _ => by simp) le_rfl).trans (one_mul _).le
  · simp [Word.eval]

/-- Countable sums. -/
theorem hasSum {ν : Type} [Countable ν] {F : ν → X → Increments → ℝ} {C : ν → ℝ} {S : ℝ}
    (h : ∀ n, Expands R (F n) (C n)) (hC : HasSum C S)
    (hG : ∀ x, ∀ z ∈ box R, HasSum (fun n => F n x z) (G x z)) : Expands R G S := by
  have h₀ := fun n => (h n).1
  choose ι hι c d hm hs hF using fun n => (h n).2
  have hb : ∑' p : Σ n, ι n, (⨆ x, ‖c p.1 p.2 x‖ₑ) * ENNReal.ofReal R ^ (d p.1 p.2).degree ≤
      ENNReal.ofReal S := by
    rw [ENNReal.tsum_sigma',← hC.tsum_eq,ENNReal.ofReal_tsum_of_nonneg h₀ hC.summable]
    exact ENNReal.tsum_le_tsum hs
  refine ⟨hC.nonneg h₀,Σ n, ι n,inferInstance,fun p => c p.1 p.2,fun p => d p.1 p.2,
    fun p => hm p.1 p.2,hb,fun x z hz => ?_⟩
  have hsum : Summable fun p : Σ n, ι n => c p.1 p.2 x * (d p.1 p.2).eval z :=
    Summable.of_enorm (((ENNReal.tsum_le_tsum fun p : Σ n, ι n =>
      term_le hz (c p.1 p.2) (d p.1 p.2) x).trans hb).trans_lt ENNReal.ofReal_lt_top).ne
  have he := (hsum.hasSum.sigma fun n => hF n x z hz).unique (hG x z hz)
  exact he ▸ hsum.hasSum

theorem sum {ν : Type} [Fintype ν] {F : ν → X → Increments → ℝ} {C : ν → ℝ}
    (h : ∀ n, Expands R (F n) (C n)) : Expands R (fun x z => ∑ n, F n x z) (∑ n, C n) :=
  hasSum h (hasSum_fintype C) fun _ _ _ => hasSum_fintype _

theorem add (hF : Expands R F C) (hG : Expands R G C') :
    Expands R (fun x z => F x z + G x z) (C + C') := by
  have h := sum (F := fun b : Bool => if b then F else G) (C := fun b => if b then C else C')
    (R := R) fun b => by cases b <;> simpa
  simpa using h

/-- Products. -/
theorem mul (hF : Expands R F C) (hG : Expands R G C') :
    Expands R (fun x z => F x z * G x z) (C * C') := by
  obtain ⟨h₀,ι,hι,c,d,hm,hs,hF⟩ := hF
  obtain ⟨h₀',κ,hκ,c',d',hm',hs',hG⟩ := hG
  refine ⟨mul_nonneg h₀ h₀',ι × κ,inferInstance,fun p x => c p.1 x * c' p.2 x,
    fun p => ((d p.1).1 ++ (d' p.2).1,(d p.1).2 ++ (d' p.2).2),fun p => (hm p.1).mul (hm' p.2),?_,
    fun x z hz => ?_⟩
  · rw [ENNReal.ofReal_mul h₀]
    refine le_trans ?_ (mul_le_mul' hs hs')
    rw [← ENNReal.tsum_mul_right,ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    calc _ ≤ ((⨆ x, ‖c i x‖ₑ) * ⨆ x, ‖c' j x‖ₑ) *
          ENNReal.ofReal R ^ ((d i).degree + (d' j).degree) := by
          refine mul_le_mul' (iSup_le fun x => ?_) (le_of_eq ?_)
          · rw [enorm_mul]
            exact mul_le_mul' (le_iSup (fun x => ‖c i x‖ₑ) x) (le_iSup (fun x => ‖c' j x‖ₑ) x)
          · simp only [Word.degree,List.length_append]
            congr 1
            omega
      _ = _ := by rw [pow_add]; ring
  · have h₁ := hF x z hz
    have h₂ := hG x z hz
    have hn := summable_mul_of_summable_norm (f := fun i => c i x * (d i).eval z)
      (g := fun j => c' j x * (d' j).eval z) h₁.summable.abs h₂.summable.abs
    refine (congrArg (HasSum · _) (funext fun p => ?_)).mp (h₁.mul h₂ hn)
    simp only [Word.eval,List.map_append,List.prod_append]
    ring

theorem smul (a : ℝ) (hF : Expands R F C) : Expands R (fun x z => a * F x z) (|a| * C) :=
  (const (a := fun _ => a) measurable_const (abs_nonneg a) fun _ => le_rfl).mul hF

theorem pow (hF : Expands R F C) (n : ℕ) : Expands R (fun x z => F x z ^ n) (C ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem list_prod {α : Type*} {F : α → X → Increments → ℝ} (h : ∀ a, Expands R (F a) C)
    (l : List α) : Expands R (fun x z => (l.map fun a => F a x z).prod) (C ^ l.length) := by
  induction l with
  | nil => simpa only [List.map_nil,List.prod_nil,List.length_nil,pow_zero] using one
  | cons a l ih =>
    simpa only [List.map_cons,List.prod_cons,List.length_cons,pow_succ'] using (h a).mul ih

theorem fin_prod {n : ℕ} {F : Fin n → X → Increments → ℝ} (h : ∀ a, Expands R (F a) C) :
    Expands R (fun x z => ∏ a, F a x z) (C ^ n) := by
  induction n with
  | zero => simpa only [Finset.univ_eq_empty,Finset.prod_empty,pow_zero] using one
  | succ n ih =>
    simpa only [Fin.prod_univ_succ,pow_succ'] using (h 0).mul (ih fun a => h a.succ)

/-- Reciprocals of small perturbations of one. -/
theorem inv (hF : Expands R F C) (hC : C < 1) :
    Expands R (fun x z => (1 + F x z)⁻¹) (1 - C)⁻¹ := by
  refine hasSum (F := fun n x z => (-1 * F x z) ^ n) (fun n => (hF.smul (-1)).pow n)
    (by simpa using hasSum_geometric_of_lt_one hF.1 hC) fun x z hz => ?_
  have h := hasSum_geometric_of_abs_lt_one (r := -1 * F x z)
    (by simpa using (hF.abs_le x hz).trans_lt hC)
  have he : 1 - -1 * F x z = 1 + F x z := by ring
  rwa [he] at h

end Expands

/-- The contraction of a coefficient with powers of the two increments. -/
def contract {k l : ℕ} (c : (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ) (z : Increments) : ℝ :=
  ∑ I, ∑ J, c I J * ((∏ a, z.1 (I a)) * ∏ a, z.2 (J a))

/-- The supremum of the component absolute sum of a coefficient tensor. -/
def coefficientSize {O : Type*} [Fintype O] {k l : ℕ}
    (c : X → O → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ) : ℝ≥0∞ :=
  ⨆ x, ∑ o, ∑ I, ∑ J, ‖c x o I J‖ₑ

/-- Pairs of words by their bidegree. -/
def wordEquiv : (Σ p : ℕ × ℕ, (Fin p.1 → Fin 3) × (Fin p.2 → Fin 3)) ≃ Word :=
  Equiv.trans ⟨fun s => (⟨s.1.1,s.2.1⟩,⟨s.1.2,s.2.2⟩),fun t => ⟨(t.1.1,t.2.1),(t.1.2,t.2.2)⟩,
    fun _ => rfl,fun _ => rfl⟩ (List.equivSigmaTuple.symm.prodCongr List.equivSigmaTuple.symm)

theorem word_degree (s : Σ p : ℕ × ℕ, (Fin p.1 → Fin 3) × (Fin p.2 → Fin 3)) :
    (wordEquiv s).degree = s.1.1 + s.1.2 := by
  change (List.ofFn s.2.1).length + (List.ofFn s.2.2).length = _
  rw [List.length_ofFn,List.length_ofFn]

theorem word_eval (s : Σ p : ℕ × ℕ, (Fin p.1 → Fin 3) × (Fin p.2 → Fin 3)) (z : Increments) :
    (wordEquiv s).eval z = (∏ a, z.1 (s.2.1 a)) * ∏ a, z.2 (s.2.2 a) := by
  change ((List.ofFn s.2.1).map z.1).prod * ((List.ofFn s.2.2).map z.2).prod = _
  rw [List.map_ofFn,List.map_ofFn,List.prod_ofFn,List.prod_ofFn]
  rfl

/-- The coefficients of equal words are added. -/
theorem Expands.words (hR : 0 < R) (h : Expands R F C) : ∃ c : Word → X → ℝ,
    (∀ w, Measurable (c w)) ∧
    ∑' w, (⨆ x, ‖c w x‖ₑ) * ENNReal.ofReal R ^ w.degree ≤ ENNReal.ofReal C ∧
    ∀ x, ∀ z ∈ box R, HasSum (fun w => c w x * w.eval z) (F x z) := by
  obtain ⟨h₀,ι,hι,c,d,hm,hs,hF⟩ := h
  have hf : ∑' w, (∑' i : {i // d i = w}, ⨆ x, ‖c i x‖ₑ) * ENNReal.ofReal R ^ w.degree ≤
      ENNReal.ofReal C := by
    refine le_of_eq_of_le ?_ hs
    rw [← (Equiv.sigmaFiberEquiv d).tsum_eq,ENNReal.tsum_sigma']
    refine tsum_congr fun w => ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => by
      change _ = (⨆ x, ‖c i.1 x‖ₑ) * ENNReal.ofReal R ^ (d i.1).degree
      rw [i.2]
  have hw (x : X) (w : Word) : Summable fun i : {i // d i = w} => c i x := by
    refine Summable.of_enorm ((ENNReal.tsum_le_tsum fun i : {i // d i = w} =>
      le_iSup (fun x => ‖c i x‖ₑ) x).trans_lt ?_).ne
    have h₁ := ((ENNReal.le_tsum w).trans hf).trans_lt ENNReal.ofReal_lt_top
    rcases ENNReal.mul_lt_top_iff.mp h₁ with h | h | h
    · exact h.1
    · exact h ▸ ENNReal.zero_lt_top
    · exact absurd h (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne')
  refine ⟨fun w x => ∑' i : {i // d i = w}, c i x,fun w => ?_,?_,fun x z hz => ?_⟩
  · exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset {i // d i = w}))
      (f := fun (s : Finset {i // d i = w}) x => ∑ i ∈ s, c i.1 x) (fun s => by fun_prop)
      (tendsto_pi_nhds.mpr fun x => (hw x w).hasSum)
  · refine (ENNReal.tsum_le_tsum fun w => mul_le_mul' (iSup_le fun x => ?_) le_rfl).trans hf
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
      le_iSup (fun x => ‖c i.1 x‖ₑ) x)
  · refine ((Equiv.sigmaFiberEquiv d).hasSum_iff.mpr (hF x z hz)).sigma fun w => ?_
    refine (congrArg (HasSum · _) (funext fun i => ?_)).mp
      ((hw x w).hasSum.mul_right (w.eval z))
    change _ = c i.1 x * (d i.1).eval z
    rw [i.2]

/-- Collection of an array of series into tensor coefficients of each bidegree. The sum of their
sizes with the powers of `R` is at most the sum of the weighted sizes. -/
theorem collect {O : Type*} [Fintype O] {F : O → X → Increments → ℝ} {C : O → ℝ} (hR : 0 < R)
    (h : ∀ o, Expands R (F o) (C o)) :
    ∃ c : ∀ k l : ℕ, X → O → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ,
      (∀ k l o I J, Measurable fun x => c k l x o I J) ∧
      ∑' p : ℕ × ℕ, coefficientSize (c p.1 p.2) * ENNReal.ofReal R ^ (p.1 + p.2) ≤
        ENNReal.ofReal (∑ o, C o) ∧
      ∀ x o, ∀ z ∈ box R, HasSum (fun p : ℕ × ℕ => contract (c p.1 p.2 x o) z) (F o x z) := by
  choose c hm hs hF using fun o => (h o).words hR
  refine ⟨fun k l x o I J => c o (wordEquiv ⟨(k,l),I,J⟩) x,fun k l o I J => hm o _,?_,
    fun x o z hz => ?_⟩
  · have hsize (p : ℕ × ℕ) : coefficientSize (fun x o I J => c o (wordEquiv ⟨p,I,J⟩) x) ≤
        ∑ o, ∑ q : (Fin p.1 → Fin 3) × (Fin p.2 → Fin 3), ⨆ x, ‖c o (wordEquiv ⟨p,q⟩) x‖ₑ := by
      refine iSup_le fun x => Finset.sum_le_sum fun o _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
        le_iSup (fun x => ‖c o (wordEquiv ⟨p,I,J⟩) x‖ₑ) x
    rw [ENNReal.ofReal_sum_of_nonneg fun o _ => (h o).1]
    calc _ ≤ ∑' p : ℕ × ℕ, ∑ o, ∑ q : (Fin p.1 → Fin 3) × (Fin p.2 → Fin 3),
          (⨆ x, ‖c o (wordEquiv ⟨p,q⟩) x‖ₑ) *
            ENNReal.ofReal R ^ (wordEquiv ⟨p,q⟩).degree := by
          refine ENNReal.tsum_le_tsum fun p => (mul_le_mul' (hsize p) le_rfl).trans_eq ?_
          simp only [Finset.sum_mul,word_degree]
      _ = ∑ o, ∑' w, (⨆ x, ‖c o w x‖ₑ) * ENNReal.ofReal R ^ w.degree := by
          rw [Summable.tsum_finsetSum fun o _ => ENNReal.summable]
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [← wordEquiv.tsum_eq,ENNReal.tsum_sigma']
          simp only [tsum_fintype]
      _ ≤ _ := Finset.sum_le_sum fun o _ => hs o
  · refine (wordEquiv.hasSum_iff.mpr (hF o x z hz)).sigma fun p => ?_
    have h := hasSum_fintype fun q : (Fin p.1 → Fin 3) × (Fin p.2 → Fin 3) =>
      c o (wordEquiv ⟨p,q⟩) x * (wordEquiv ⟨p,q⟩).eval z
    rw [Fintype.sum_prod_type] at h
    simpa only [contract,word_eval,Function.comp_apply] using h

end Curvature.Angular.Assembled
