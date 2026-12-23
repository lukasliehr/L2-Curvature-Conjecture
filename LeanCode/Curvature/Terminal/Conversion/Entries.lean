import Curvature.Terminal.Slots
import Curvature.Terminal.System
import Curvature.Terminal.Conversion.Mixed
import Curvature.Calculus.IntrinsicPolynomials

/-!
# Coordinate values of weighted contractions

For `st:terminal-all:conversion`. The covariant derivatives of the Ricci
tensor and of the second form have the coordinate recursion of the
intrinsic polynomials in every chart. A weighted contraction then has one
expression in the entries of the metric, its inverse and the products of
derivatives of `g` and `k`. The expression depends on the contraction and
the free indices alone.
-/

open Filter Module Set IsManifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Conversion

open Harmonic (X metricMatrix)
open Calculus.ProductDerivative (Index Expression HasExpansion Component)
open Harmonic.ExteriorChart.Orders (Base covariant covariant_expansion secondBase
  second_expansion)
open Calculus.IntrinsicPolynomials (ricciEntry ricci_expansion)
open Tensor.WeightedContractions (Factor Term arity factorEntries atPoint)
open RicciCoordinates (part axis Γ)
open Atlas (coordinateBasis)
local notation "I" => 𝓘(ℝ,X)
local notation "B" => Initial.basis

section Syntax

/-- The entry of a factor in the coordinate frame. -/
def entry : (a : Factor) → (Fin a.rank → Index) → Expression
  | .g, (A : Fin 2 → Index) => fun G _ x => G x (A 0) (A 1)
  | .k, (A : Fin 2 → Index) => secondBase (A 0) (A 1)
  | .R n, (A : Fin (2+n) → Index) => covariant ricciEntry n A
  | .J n, (A : Fin (2+(n+1)) → Index) => covariant secondBase (n+1) A

def entries : (l : List Factor) → (Fin (arity l) → Index) → Expression
  | [], _ => 1
  | a::l, A => entry a (A ∘ Fin.castAdd (arity l)) * entries l (A ∘ Fin.natAdd a.rank)

variable {s w : ℕ}

def term (t : Term s w) (A : Fin s → Index) : Expression :=
  ∑ P : Fin t.pairs → Index × Index,
    Calculus.ProductDerivative.coefficient
      (MvPolynomial.C t.coefficient * ∏ i, MvPolynomial.X (P i)) *
        entries t.factors (t.labels P A)

/-- The coordinate entry of a sum of contractions. -/
def total : Tensor.WeightedContractions.Expression s w → (Fin s → Index) → Expression
  | [], _ => 0
  | t::e, A => term t A + total e A

theorem one_mixed : Mixed 0 0 (1 : Expression) :=
  (Mixed.base (HasExpansion.coefficient 1)).congr fun _ _ _ => by
    simp [Calculus.ProductDerivative.coefficient]

theorem entry_mixed (a : Factor) (A : Fin a.rank → Index) :
    Mixed a.weight (min 1 a.weight) (entry a A) := by
  cases a with
  | g =>
    change Fin 2 → Index at A
    exact (one_mixed.metric (A 0) (A 1)).congr fun _ _ _ => (mul_one _).symm
  | k => exact .base (second_expansion _ _)
  | R n =>
    have h : min 1 (Factor.R n).weight = 1 := by simp [Factor.weight]
    rw [h]
    exact (Mixed.base (covariant_expansion ricci_expansion n A)).cast (Nat.add_comm _ _)
  | J n =>
    have h : min 1 (Factor.J n).weight = 1 := by simp [Factor.weight]
    rw [h]
    exact (Mixed.base (covariant_expansion second_expansion (n+1) A)).cast (Nat.add_comm _ _)

theorem entries_mixed (l : List Factor) (A : Fin (arity l) → Index) :
    Mixed (l.map Factor.weight).sum (min 1 (l.map Factor.weight).sum) (entries l A) := by
  induction l with
  | nil => exact one_mixed
  | cons a l ih =>
    refine ((entry_mixed a _).mul (ih _)).mono ?_
    rw [List.map_cons,List.sum_cons]
    omega

theorem term_mixed (hw : 1 ≤ w) (t : Term s w) (A : Fin s → Index) :
    Mixed w 1 (term t A) := by
  refine Mixed.sum fun P => ?_
  have h := (Mixed.base (HasExpansion.coefficient
    (MvPolynomial.C t.coefficient * ∏ i, MvPolynomial.X (P i)))).mul
      (entries_mixed t.factors (t.labels P A))
  rw [t.weight_eq,min_eq_left hw,zero_add,zero_add] at h
  exact h

theorem total_mixed (hw : 1 ≤ w) (e : Tensor.WeightedContractions.Expression s w)
    (A : Fin s → Index) : Mixed w 1 (total e A) := by
  induction e with
  | nil => exact .zero
  | cons t e ih => exact (term_mixed hw t A).add ih

end Syntax

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {γ k : BilinearField I M} (hγ : IsRiemannian I γ) {χ : OpenPartialHomeomorph M X}
    (hc : χ ∈ maximalAtlas I ∞ M)

include hc

/-- The covariant derivative of a covariant tensor in any chart. -/
theorem chart_step {s : ℕ} {F : Tensor.Field X M 0 s} (hF : Tensor.RegularOn B ∞ F univ)
    {p : M} (hp : p ∈ χ.source) (A : Fin (s+1) → Spatial) :
    Tensor.inChart B χ (Tensor.covariantDerivative B hγ.toSmoothMetric F) Fin.elim0 A (χ p) =
      part (A 0) (Tensor.inChart B χ F Fin.elim0 (Fin.tail A)) (χ p) -
        ∑ v, ∑ m, Γ (metricMatrix χ γ) m (A 0) (Fin.tail A v) (χ p) *
          Tensor.inChart B χ F Fin.elim0 (Function.update (Fin.tail A) v m) (χ p) := by
  have hy := χ.map_source hp
  have hb (a : Fin 3) : Initial.basis a = axis a := RicciCoordinates.basis_apply a
  have hs (a u v : Fin 3) :
      (Initial.basis).dualBasis a
        (Chart.christoffel (Atlas.coefficients χ γ) (χ p) (axis u) (axis v)) =
      Γ (metricMatrix χ γ) a u v (χ p) := by
    rw [Module.Basis.dualBasis_apply,RicciCoordinates.Γ_chart (Harmonic.metricMatrix_two hγ hc)
      (Harmonic.smooth_metricMatrix hγ hc) hy,Harmonic.field_metricMatrix]
    exact RicciCoordinates.basis_repr _ _
  rw [Tensor.covariantDerivative_inChart hγ.toSmoothMetric hc hp isOpen_univ (mem_univ _) hF,
    Tensor.covarAt_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,add_zero]
  simp only [hb,hs]
  rfl

/-- Iterated covariant derivatives of a two-tensor. -/
theorem covariant_entry {F : ∀ n, Tensor.Field X M 0 (2+n)}
    (h₀ : Tensor.RegularOn B ∞ (F 0) univ)
    (hs : ∀ n, F (n+1) = Tensor.covariantDerivative B hγ.toSmoothMetric (F n))
    {u : Base} {K : X → Block}
    (he : ∀ i j {p}, p ∈ χ.source → Tensor.inChart B χ (F 0) Fin.elim0 ![i,j] (χ p) =
      u i j (metricMatrix χ γ) K (χ p))
    (n : ℕ) (A : Fin (2+n) → Index) {p : M} (hp : p ∈ χ.source) :
    Tensor.inChart B χ (F n) Fin.elim0 A (χ p) = covariant u n A (metricMatrix χ γ) K (χ p) := by
  have hr (n : ℕ) : Tensor.RegularOn B ∞ (F n) univ := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      rw [hs]
      exact Tensor.smooth_covariantDerivative hγ.toSmoothMetric isOpen_univ ih
  induction n generalizing p with
  | zero =>
    have h : ![A 0,A 1] = A := by funext i; fin_cases i <;> rfl
    rw [← h]
    exact he _ _ hp
  | succ n ih =>
    have hh : Tensor.inChart B χ (F n) Fin.elim0 (Fin.tail A) =ᶠ[𝓝 (χ p)]
        covariant u n (Fin.tail A) (metricMatrix χ γ) K := by
      filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
      obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
      exact ih _ hq
    rw [hs,chart_step hγ hc (hr n) hp A,part,hh.fderiv_eq]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_)
    rw [ih _ hp]
    rfl

variable (hk : Tensor.RegularOn B ∞ (Tensor.ofFormField k) univ) {p : M} (hp : p ∈ χ.source)

include hp in
theorem form_entry (k : BilinearField I M) (A : Fin 2 → Index) :
    Tensor.inChart B χ (Tensor.ofFormField k) Fin.elim0 A (χ p) =
      metricMatrix χ k (χ p) (A 0) (A 1) := by
  rw [Tensor.inChart_ofFormField B hc k Fin.elim0 A (χ.map_source hp)]
  simp [metricMatrix,Initial.basis,Sobolev.axis]

theorem entry_apply (a : Factor) (A : Fin a.rank → Index) :
    Tensor.components (coordinateBasis hc hp B) 0 _ (a.value hγ hk.coarea p) (Fin.elim0,A) =
      entry a A (metricMatrix χ γ) (metricMatrix χ k) (χ p) := by
  rw [← Tensor.inChart_apply B hc hp]
  cases a with
  | g => exact form_entry hc hp γ A
  | k => exact form_entry hc hp k A
  | R n =>
    refine covariant_entry hγ hc (F := fun n => hγ.ricciJetTensor n) (u := ricciEntry)
      (Harmonic.ricci_regular hγ B) (fun n => hγ.toSmoothMetric.ricciJetTensor_succ B n)
      (fun i j q hq => ?_) n A hp
    rw [Tensor.inChart_apply B hc hq,Tensor.components_eq_evaluate]
    refine (Harmonic.ricci_apply hγ _ _).trans ?_
    change hγ.ricciValue q (coordinateBasis hc hq B i) (coordinateBasis hc hq B j) =
      RicciCoordinates.ricci (metricMatrix χ γ) (χ q) i j
    rw [Harmonic.ricci_inChart hγ hc hq,Harmonic.metricMatrix_ricci hγ hc (χ.map_source hq),
      Atlas.coordinateBasis_apply,Atlas.coordinateBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    simp [Initial.basis,Sobolev.axis]
  | J n =>
    exact covariant_entry hγ hc (F := fun n => hγ.covJets hk.coarea n) (u := secondBase)
      (K := metricMatrix χ k) hk (fun n => hγ.covJets_succ hk.coarea n)
      (fun i j q hq => form_entry hc hq k ![i,j]) (n+1) A hp

theorem entries_apply (l : List Factor) (A : Fin (arity l) → Index) :
    (factorEntries (atPoint hγ hk.coarea p) (coordinateBasis hc hp B) l A).prod =
      entries l A (metricMatrix χ γ) (metricMatrix χ k) (χ p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [factorEntries,List.prod_cons,ih]
    exact congrArg (· * _) (entry_apply hγ hc hk hp a _)

/-- The coordinate entries of a contraction expression. -/
theorem total_apply {s w : ℕ} (e : Tensor.WeightedContractions.Expression s w)
    (A : Fin s → Index) :
    Tensor.components (coordinateBasis hc hp B) 0 s (e.value hγ hk.coarea p) (Fin.elim0,A) =
      total e A (metricMatrix χ γ) (metricMatrix χ k) (χ p) := by
  induction e with
  | nil => simp [total]
  | cons t e ih =>
    rw [Tensor.WeightedContractions.Expression.value_cons,Pi.add_apply,map_add,Pi.add_apply,ih]
    refine congrArg (· + _) ?_
    rw [t.value_components,System.inverse_gram hc hp hγ,Finset.mul_sum,term]
    simp only [Finset.sum_apply,Pi.mul_apply]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [entries_apply hγ hc hk hp,← mul_assoc]
    refine congrArg (· * _) ?_
    simp [Calculus.ProductDerivative.coefficient]

end Curvature.Terminal.Conversion
