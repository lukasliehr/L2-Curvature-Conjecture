import Curvature.Restart.NormalBounds.Ordered
import Curvature.ClassicalLapse.Continuation.Initial
import Curvature.Hilbert.NFAtlas

/-!
# One bound for the original charts on all compact prefixes

For Step 2 of Lemma 133.16 choose the time endpoint midway from
the time under consideration to b. The chart system and constants
are chosen before this endpoint. All uses of the development are
restricted to earlier times.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (X metricMatrix volumeMeasure)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

open ClassicalLapse (m₀ hSize)

variable {D : MaximalData} {H : EndData D}

def U (C : InitialCharts H) (B κ : ℝ) (A : ℕ → ℝ) (q : ℕ) :=
  ClassicalLapse.NFAtlas.cost C.N q C.c C.S₀ B κ (m₀ D + B*A 0 + A (q+3))
    (hSize (q+2) (C.A.first D.g)).toReal

theorem U_nonneg (C : InitialCharts H) (B κ : ℝ) (A : ℕ → ℝ) (q : ℕ) :
    0 ≤ U C B κ A q :=
  ClassicalLapse.NFAtlas.rounded_nonneg _ _ _

def M (C : InitialCharts H) (B κ : ℝ) (A : ℕ → ℝ) :=
  1 + √H.R * U C B κ A 0 + 3*arrayConstant*U C B κ A 2

theorem M_one (C : InitialCharts H) (B κ : ℝ) (A : ℕ → ℝ) : 1 ≤ M C B κ A := by
  have ha := U_nonneg C B κ A 0
  have hb := U_nonneg C B κ A 2
  have hc := zero_le_one.trans ClassicalLapse.one_le_arrayConstant
  exact (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) ha)).trans
    (le_add_of_nonneg_right (by positivity))

def L (C : InitialCharts H) (B κ : ℝ) := C.c * Real.exp (2*B*κ)

def Λ (H : EndData D) (B κ : ℝ) := H.Λ * Real.exp (2*B*κ)

def tail (H : EndData D) := 4*H.R+2

theorem tail_large (H : EndData D) : H.R < tail H := by unfold tail; linarith [H.pos]

private theorem size_part {N : ℕ} (q : ℕ) (i : Fin (N+1)) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Fin (N+1) → X → E) :
    Wnorm (Ω i) q 2 (u i) ≤ hSize q u :=
  Finset.single_le_sum_of_canonicallyOrdered (f := fun j => Wnorm (Ω j) q 2 (u j))
    (Finset.mem_univ i)

theorem compact (C : InitialCharts H) {b b' κ r s : ℝ} {A : ℕ → ℝ}
    (P : Family C.A 0 s 0) (hg : P.g 0 = D.g)
    (hc : P.c = C.c) (hS : P.S₀ = C.S₀) (hK : P.K ≤ κ)
    (hQ : ∀ j, P.Q j ≤ m₀ D + b*A 0 + A j) (hA : ∀ j, 0 ≤ A j)
    (hbb : b ≤ b') (hsb' : s ≤ b') (hrs : r ∈ Icc 0 s) :
    ChartBound C.A (P.g r) (P.k r) (P.n r) (U C b' κ A) ∧
    ∀ i, Green.Comparison (P.g r) (C.A.chart i) (C.A.chart i).source (L C b' κ) := by
  have he (q : ℕ) : P.size q r ≤ ENNReal.ofReal (U C b' κ A q) := by
    refine (le_iSup (fun y : Icc 0 s => P.size q y.val) ⟨r,hrs⟩).trans
      ((P.nf_atlas q).2.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hc,hS,hg]
    exact ClassicalLapse.NFAtlas.cost_mono C.N q le_rfl le_rfl hsb' hK
      ((hQ _).trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hbb (hA 0))) le_rfl)) le_rfl
  constructor
  · apply chart_bound (U_nonneg C b' κ A)
    · exact fun i => ⟨ClassicalLapse.NFAtlas.form_smooth P r hrs i,ClassicalLapse.NFAtlas.kArray_smooth P r hrs i,
        (ClassicalLapse.NFAtlas.n_smooth P r hrs i).mono (C.A.subset i)⟩
    · intro q i
      obtain ⟨h₁,h₂,h₃⟩ := (P.nf_atlas q).1 r hrs
      exact ⟨h₁ i,h₂ i,h₃ i⟩
    · intro q i
      exact (add_le_add (add_le_add (size_part q i (C.A.first (P.g r)))
        (size_part q i (C.A.form (P.k r)))) (size_part q i (C.A.df (P.n r)))).trans (he q)
  intro i
  have h₀ := P.chart_comparison r hrs i
  have hl : P.c * P.C ≤ L C b' κ := by
    rw [hc,L,Family.C,sub_zero]
    have hh := zero_lt_one.trans_le C.one
    have hk := P.K_nonneg
    have hb' := P.lt.trans_le hsb'
    gcongr
  refine ⟨h₀.source,h₀.one.trans hl,fun y hy v => ?_⟩
  obtain ⟨hl',hu⟩ := h₀.bound y hy v
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ h₀.positive hl) (sq_nonneg _)).trans hl',
    hu.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))⟩

end Curvature.Restart.NormalBounds
