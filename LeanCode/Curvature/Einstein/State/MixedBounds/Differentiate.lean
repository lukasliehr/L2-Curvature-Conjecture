import Curvature.Einstein.State.MixedBounds.Rules

/-!
# Replacing time derivatives by spatial expressions

For `st:a15-wave:iteration`, a derivative of a coefficient inserts the
velocity row. A derivative of a state jet is the corresponding jet of
the normalized right-hand side, including at the endpoints. Induction
therefore gives a bound for every mixed derivative with precisely the
sum of the spatial and temporal orders.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.MixedBounds

open Reduction (E State)
open Commutator (Slice Bound)
open Weighted (degree)
open Sobolev (MultiIndex axis)
open Mixed (derivs)

variable {L : Region}

theorem derivative_state (L : Region) (α : MultiIndex 3) :
    Derivative (fun Z : Slice L => derivs axis α Z.V)
      (fun Z => derivs axis α (source Z)) := by
  intro K T G U h he t ht x
  have hh := h.jet_derivative h.smooth he α ht x
  dsimp only [source]
  rw [sample_G h ht,sample_V h ht]
  apply hh.congr_of_mem _ ht
  intro s hs
  simp only [sample_V h hs,jets]

theorem derivative_coefficient (L : Region) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : E → V} (ha : ContDiffOn ℝ ∞ A Reduction.domain) :
    Derivative (fun Z : Slice L => A ∘ Z.G)
      (fun Z x => fderiv ℝ A (Z.G x) (Reduction.row 0 (Z.V x))) := by
  intro K T G U h he t ht x
  have hu := (ha.contDiffAt (Reduction.domain_open.mem_nhds
    (Reduction.region_subset L (h.values t ht x)))).differentiableAt (by simp)
  have hd := hu.hasFDerivAt.comp_hasDerivWithinAt t (h.toStatePath.time_derivative ht x)
  dsimp only
  rw [sample_G h ht,sample_V h ht]
  apply hd.congr_of_mem _ ht
  intro s hs
  simp only [sample_G h hs,Function.comp_apply]

theorem differentiate (L : Region) (k : ℕ) :
    Rule k 0 1 1 (fun Z : Slice L => Z.V) ∧ Coefficients L k := by
  induction k with
  | zero =>
    refine ⟨⟨fun Z => Z.smoothV,fun α => ?_⟩,fun _ _ _ _ ha => Bound.coefficient_zero L ha⟩
    exact (Bound.V_jet L α).mono (by omega) le_rfl le_rfl (by omega)
  | succ k ih =>
    obtain ⟨hv,hc⟩ := ih
    refine ⟨⟨fun Z => Z.smoothV,fun α => ?_⟩,?_⟩
    · refine ⟨(hv.jet α).bound,(fun Z => derivs axis α (source Z)),derivative_state L α,?_⟩
      exact ((source_rule hv hc).jet α).mono (by omega) le_rfl (by omega)
    · intro V _ _ A ha
      refine ⟨Bound.coefficient_zero L ha,(fun Z x => fderiv ℝ A (Z.G x) (Reduction.row 0 (Z.V x))),
        derivative_coefficient L ha,?_⟩
      have hd := ha.fderiv_of_isOpen Reduction.domain_open (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
      have hw : Chain k 0 1 1 (fun Z : Slice L => Reduction.row 0 ∘ Z.V) := by
        simpa only [Mixed.derivs_zero,Weighted.degree_zero,add_zero,Function.comp_def] using
          (hv.jet 0).linear (Reduction.row 0)
      exact ((hc _ _ hd).apply hw).mono (by omega) (by omega) (by omega)

theorem mixed_expression (L : Region) (k : ℕ) (α : MultiIndex 3) :
    ∃ v, Bound (degree α + k) 0 1 (1 + degree α + k) v ∧
      ∀ {K : Region} {T : ℝ} {G : Field E} {U : Field State},
        ∀ h : SmoothPath K L T G U, Solves T G U U → ∀ t ∈ Icc (-T) T, ∀ x,
          iteratedDerivWithin k (fun s => jets α U s x) (Icc (-T) T) t =
            v (sample h t) x := by
  obtain ⟨v,hv,he⟩ := ((differentiate L k).1.jet α).terminal
  refine ⟨v,by simpa only [zero_add] using hv,?_⟩
  intro K T G U h hs t ht x
  have ha : EqOn (fun s => jets α U s x)
      (fun s => derivs axis α (sample h s).V x) (Icc (-T) T) := by
    intro s h'
    simp only [jets,sample_V h h']
  exact ((iteratedDerivWithin_congr (n := k) ha) ht).trans (he h hs t ht x)

end Curvature.Einstein.Iteration.MixedBounds
