import Curvature.Hilbert.NFAtlas.Matrix

/-!
# From covariant derivatives to spatial partials

For Lemma 6.36 the induction is simultaneous in tensor rank. In the
derivative of each entry there is precisely one connection correction
per old slot. The coordinate size of the covariant jets enters linearly,
including when those jets vanish.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)
open Tensor (Field RegularOn inChart covariantDerivative smooth_covariantDerivative)
open RicciCoordinates (Γ)
open Harmonic (metricMatrix_two smooth_metricMatrix field_metricMatrix)

def covCost (C : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, r => 1 + covCost C m (r+1) +
      r * (3 * (2^m * gammaCost C m * covCost C m r))

theorem covCost_one {C : ℝ} (hc : 0 ≤ C) (m r : ℕ) : 1 ≤ covCost C m r := by
  induction m generalizing r with
  | zero => exact le_rfl
  | succ m ih =>
    have h₀ := zero_le_one.trans (ih r)
    have h₁ := zero_le_one.trans (ih (r+1))
    have h₂ := gammaCost_nonneg hc m
    rw [covCost]
    exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right (by positivity))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X}
    {r : ℕ} {T : Field X M 0 r} {p : Site} {C w : ℝ} {m : ℕ}

abbrev Lower (r : ℕ) := Fin r → Fin 3

def component (χ : OpenPartialHomeomorph M X) (T : Field X M 0 r) (j : Lower r) :=
  inChart Initial.basis χ T Fin.elim0 j

omit [IsManifold I ∞ M] in
theorem component_smooth (hχ : χ ∈ maximalAtlas I ∞ M)
    (hT : RegularOn Initial.basis ∞ T univ) (j : Lower r) :
    ContDiffOn ℝ ∞ (component χ T j) χ.target :=
  (hT χ hχ Fin.elim0 j).mono (fun _ hx => ⟨hx,trivial⟩)

theorem connection_entry (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    {x : X} (hx : x ∈ χ.target) (a i j : Fin 3) :
    Initial.basis.dualBasis a (Chart.christoffel (Curvature.Atlas.coefficients χ g) x
      (Initial.basis i) (Initial.basis j)) = Γ (metricMatrix χ g) a i j x := by
  rw [RicciCoordinates.Γ_chart (metricMatrix_two hg hχ) (smooth_metricMatrix hg hχ) hx,
    field_metricMatrix,Module.Basis.dualBasis_apply]
  rw [show Initial.basis = RicciCoordinates.basis 3 from rfl]
  rw [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]

theorem component_part (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hT : RegularOn Initial.basis ∞ T univ) (j : Lower r) (i : Fin 3) :
    EqOn (part i (component χ T j)) (fun y =>
      component χ (covariantDerivative Initial.basis hg.toSmoothMetric T) (Fin.cons i j) y +
        ∑ l, ∑ a, Γ (metricMatrix χ g) a i (j l) y * component χ T (Function.update j l a) y)
      χ.target := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  have he := Tensor.covariantDerivative_inChart hg.toSmoothMetric hχ hx isOpen_univ
    (mem_univ _) hT Fin.elim0 (Fin.cons i j)
  simp only [Fin.cons_zero,Fin.tail_cons,Tensor.covarAt_apply,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,connection_entry hg hχ hy] at he
  rw [part,show axis i = Initial.basis i from (RicciCoordinates.basis_apply i).symm]
  exact sub_eq_iff_eq_add.mp he.symm

def EntriesBound (hg : IsRiemannian I g) (χ : OpenPartialHomeomorph M X) (x : X) (w : ℝ) :
    ℕ → {r : ℕ} → Field X M 0 r → Prop
  | 0, _, T => ∀ j, |component χ T j x| ≤ w
  | m+1, _, T => EntriesBound hg χ x w m T ∧
      EntriesBound hg χ x w m (covariantDerivative Initial.basis hg.toSmoothMetric T)

theorem EntriesBound.value {hg : IsRiemannian I g} {x : X} (h : EntriesBound hg χ x w m T)
    (j : Lower r) : |component χ T j x| ≤ w := by
  induction m with
  | zero => exact h j
  | succ m ih => exact ih h.1

theorem covariant_bound (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p.U = χ.target) (hG : MetricJet p m C (metricMatrix χ g)) (hw : 0 ≤ w)
    (hT : RegularOn Initial.basis ∞ T univ) (h : EntriesBound hg χ p.x w m T)
    (j : Lower r) : Jet p m (covCost C m r * w) (component χ T j) := by
  induction m generalizing r with
  | zero =>
    refine Jet.zero (hp.symm ▸ component_smooth hχ hT j) ?_
    simpa [covCost] using h.value j
  | succ m ih =>
    have hs : ContDiffOn ℝ ∞ (component χ T j) p.U := hp.symm ▸ component_smooth hχ hT j
    have hc := zero_le_one.trans hG.one
    have hv := (h.value j).trans (le_mul_of_one_le_left hw (covCost_one hc (m+1) r))
    have hl := hG.lower (Nat.le_succ m)
    have hL := zero_le_one.trans p.one
    refine Jet.succ hs hv fun i => ?_
    have h₁ := ih hl (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hT)
      h.2 (Fin.cons i j)
    have h₂ := Jet.sum (ι := Fin r) fun l => Jet.sum (ι := Fin 3) fun a =>
      (hG.gamma a i (j l)).mul (ih hl hT h.1 (Function.update j l a))
    have he := component_part hg hχ hT j i
    rw [← hp] at he
    refine ((h₁.add h₂).congr he.symm).mono ?_
    simp only [covCost,Fintype.card_fin,Nat.cast_ofNat]
    have hn := mul_nonneg (zero_le_one.trans (covCost_one hc m (r+1))) hw
    linarith only [mul_nonneg hw hL,le_mul_of_one_le_right hn p.one]

end NFAtlas
end Curvature.ClassicalLapse
