import Curvature.Harmonic.Exterior.Orders.Majorant

/-!
# Homogeneous products with metric entries as coefficients

For `st:terminal-all:conversion`. The contractions of the lower ambient
jets contain entries of the metric besides those of its inverse. The class
`Mixed d N` adds them to the expansions of degree `d` with at least `N`
factors. It is closed under products and derivatives, and the metric
entries disappear in the final absolute bound.
-/

open Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Conversion

open Calculus.ProductDerivative (Index Field Expression Data HasExpansion Factor Term step X)
open Harmonic.ExteriorChart.Orders (Terms Valid Box cost cost_append cost_nonneg total_bound)
open RicciCoordinates (part part_coord)

/-- Sums of expansions multiplied by entries of the metric. -/
inductive Mixed (d N : ℕ) : Expression → Prop
  | base {u : Expression} : HasExpansion d N u → Mixed d N u
  | metric {u : Expression} (a b : Index) :
      Mixed d N u → Mixed d N (fun G J x => G x a b * u G J x)
  | add {u v : Expression} : Mixed d N u → Mixed d N v → Mixed d N (u+v)
  | congr {u v : Expression} : Mixed d N u →
      (∀ {O G J}, Data O G J → EqOn (v G J) (u G J) O) → Mixed d N v

namespace Mixed

variable {d N d' N' : ℕ} {u v : Expression}

theorem mono (h : Mixed d N u) {n : ℕ} (hn : n ≤ N) : Mixed d n u := by
  induction h with
  | base h => exact .base (h.mono hn)
  | metric a b _ ih => exact .metric a b ih
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | congr _ he ih => exact .congr ih he

theorem zero : Mixed d N 0 := .base .zero

theorem cast (h : Mixed d N u) (hd : d = d') : Mixed d' N u := hd ▸ h

theorem sum {ι : Type*} [Fintype ι] {U : ι → Expression} (h : ∀ i, Mixed d N (U i)) :
    Mixed d N (∑ i, U i) :=
  Finset.sum_induction U (Mixed d N) (fun _ _ => .add) zero fun i _ => h i

theorem mul (hu : Mixed d N u) (hv : Mixed d' N' v) : Mixed (d+d') (N+N') (u*v) := by
  induction hu with
  | base hu =>
    induction hv with
    | base hv => exact .base (hu.mul hv)
    | metric a b _ ih =>
      exact (Mixed.metric a b ih).congr fun _ _ _ => mul_left_comm _ _ _
    | add _ _ h₁ h₂ => exact (h₁.add h₂).congr fun _ _ _ => mul_add _ _ _
    | congr _ he ih => exact ih.congr fun hD x hx => congrArg _ (he hD hx)
  | metric a b _ ih => exact (Mixed.metric a b ih).congr fun _ _ _ => mul_assoc _ _ _
  | add _ _ h₁ h₂ => exact (h₁.add h₂).congr fun _ _ _ => add_mul _ _ _
  | congr _ he ih => exact ih.congr fun hD x hx => congrArg (· * _) (he hD hx)

theorem neg (hu : Mixed d N u) : Mixed d N (-u) := by
  have h := (Mixed.base (HasExpansion.coefficient (MvPolynomial.C (-1)))).mul hu
  rw [zero_add,zero_add] at h
  exact h.congr fun _ _ _ => by simp [Calculus.ProductDerivative.coefficient]

theorem entry_smooth {O : Set X} {G J : Field} (h : Data O G J) (a b : Index) :
    ContDiffOn ℝ ∞ (fun x => G x a b) O :=
  (RicciCoordinates.coord a b).contDiff.comp_contDiffOn h.metric

theorem smooth {O : Set X} {G J : Field} (h : Mixed d N u) (hD : Data O G J) :
    ContDiffOn ℝ ∞ (u G J) O := by
  induction h with
  | base h => exact h.smooth hD
  | metric a b _ ih => exact (entry_smooth hD a b).mul ih
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he ih => exact ih.congr (he hD)

/-- A derivative of a metric entry is a further factor of degree one. -/
theorem differentiate (h : Mixed d N u) (i : Index) : Mixed (d+1) N (step i u) := by
  induction h with
  | base h => exact .base (h.differentiate i)
  | @metric u a b hu ih =>
    have h₁ : Mixed (d+1) N (Factor.value ⟨.metric i a b,[]⟩ * u) :=
      (((Mixed.base (HasExpansion.factor ⟨.metric i a b,[]⟩)).mul hu).cast
        (Nat.add_comm _ _)).mono (Nat.le_add_left _ _)
    refine (h₁.add (.metric a b ih)).congr fun {O G J} hD x hx => ?_
    have hn := hD.openSet.mem_nhds hx
    have hG : DifferentiableAt ℝ G x :=
      (hD.metric.contDiffAt hn).differentiableAt (by simp)
    have ha : DifferentiableAt ℝ (fun y => G y a b) x :=
      ((entry_smooth hD a b).contDiffAt hn).differentiableAt (by simp)
    have hv : DifferentiableAt ℝ (u G J) x :=
      ((hu.smooth hD).contDiffAt hn).differentiableAt (by simp)
    change part i (fun y => G y a b * u G J y) x =
      part i G x a b * u G J x + G x a b * part i (u G J) x
    rw [← part_coord hG i a b,part,part,part,fderiv_fun_mul ha hv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  | @add u v hu hv h₁ h₂ =>
    refine (h₁.add h₂).congr fun {O G J} hD x hx => ?_
    have hn := hD.openSet.mem_nhds hx
    exact Calculus.ProductDerivative.part_add
      (((hu.smooth hD).contDiffAt hn).differentiableAt (by simp))
      (((hv.smooth hD).contDiffAt hn).differentiableAt (by simp)) i
  | @congr u v _ he ih =>
    refine ih.congr fun {O G J} hD x hx => ?_
    have hh : v G J =ᶠ[nhds x] u G J :=
      (hD.openSet.eventually_mem hx).mono fun _ hy => he hD hy
    change part i (v G J) x = part i (u G J) x
    rw [part,part,hh.fderiv_eq]

/-- Bounded entries of the metric and its inverse leave the products. -/
theorem majorant (h : Mixed d 2 u) : ∃ (L : Terms) (B : ℝ), 0 ≤ B ∧ Valid d L ∧
    ∀ {O G J x}, Data O G J → x ∈ O → Box G x 2 → (∀ a b, |G x a b| ≤ 2) →
      |u G J x| ≤ B * cost L G J x := by
  induction h with
  | base h =>
    obtain ⟨l,hl,he⟩ := h
    obtain ⟨B,hB,hb⟩ := total_bound l zero_le_two
    refine ⟨l.map Term.factors,B,hB,fun m hm => ?_,fun hD hx hi _ => ?_⟩
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      exact hl t ht
    · rw [he hD hx]
      exact hb _ _ _ hi
  | metric a b _ ih =>
    obtain ⟨L,B,hB,hL,hb⟩ := ih
    refine ⟨L,2*B,by positivity,hL,fun hD hx hi hg => ?_⟩
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hg a b) (hb hD hx hi hg) (abs_nonneg _) zero_le_two
  | add _ _ h₁ h₂ =>
    obtain ⟨L,B,hB,hL,hb⟩ := h₁
    obtain ⟨L',B',hB',hL',hb'⟩ := h₂
    refine ⟨L++L',B+B',by positivity,hL.append hL',fun {O G J x} hD hx hi hg => ?_⟩
    have h₁ := mul_nonneg hB (cost_nonneg L' G J x)
    have h₂ := mul_nonneg hB' (cost_nonneg L G J x)
    refine (abs_add_le _ _).trans ((add_le_add (hb hD hx hi hg) (hb' hD hx hi hg)).trans ?_)
    rw [cost_append]
    linear_combination h₁ + h₂
  | congr _ he ih =>
    obtain ⟨L,B,hB,hL,hb⟩ := ih
    exact ⟨L,B,hB,hL,fun hD hx hi hg => by rw [he hD hx]; exact hb hD hx hi hg⟩

/-- One list and one constant for a finite family. -/
theorem uniform {ι : Type*} [Fintype ι] {U : ι → Expression} (h : ∀ i, Mixed d 2 (U i)) :
    ∃ (L : Terms) (B : ℝ), 0 ≤ B ∧ Valid d L ∧ ∀ i, ∀ {O G J x}, Data O G J → x ∈ O →
      Box G x 2 → (∀ a b, |G x a b| ≤ 2) → |U i G J x| ≤ B * cost L G J x := by
  classical
  suffices hs : ∀ s : Finset ι, ∃ (L : Terms) (B : ℝ), 0 ≤ B ∧ Valid d L ∧
      ∀ i ∈ s, ∀ {O G J x}, Data O G J → x ∈ O → Box G x 2 → (∀ a b, |G x a b| ≤ 2) →
        |U i G J x| ≤ B * cost L G J x by
    obtain ⟨L,B,hB,hL,hb⟩ := hs Finset.univ
    exact ⟨L,B,hB,hL,fun i => hb i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[],0,le_rfl,by simp [Valid],by simp⟩
  | insert a s _ ih =>
    obtain ⟨L,B,hB,hL,hb⟩ := (h a).majorant
    obtain ⟨L',B',hB',hL',hb'⟩ := ih
    refine ⟨L++L',B+B',by positivity,hL.append hL',fun i hi {O G J x} hD hx hbox hg => ?_⟩
    have h₁ := mul_nonneg hB (cost_nonneg L G J x)
    have h₂ := mul_nonneg hB' (cost_nonneg L G J x)
    have h₃ := mul_nonneg hB (cost_nonneg L' G J x)
    have h₄ := mul_nonneg hB' (cost_nonneg L' G J x)
    rw [cost_append]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · linear_combination hb hD hx hbox hg + h₂ + h₃ + h₄
    · linear_combination hb' i hi hD hx hbox hg + h₁ + h₂ + h₃

end Mixed
end Curvature.Terminal.Conversion
