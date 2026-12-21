import Curvature.Initial.Annulus.Coordinates

/-!
# Admissibility and the exact classical input size

Definition 43.1 (`st:annulus:setting`), parts 1–2. The hypotheses
on the input use the entire open set. The data for the extension
theorem need the constraints only on the open unit ball.
-/

open Filter MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (X Spatial Sym eSym matrixField B classicalPartial)
open Weighted (Region JetIndex unweightedNorm vol)
open RicciCoordinates (field axis)

structure Input where
  domain : Region
  contains : closedBall (0 : X) 1 ⊆ (domain : Set X)
  g : X → Sym
  k : X → Sym
  metric : ContDiffOn ℝ ∞ g domain
  second : ContDiffOn ℝ ∞ k domain
  positive : ∀ x ∈ (domain : Set X), (matrixField g x).PosDef
  maximal : ∀ x ∈ (domain : Set X),
    Chart.metricTrace (field (matrixField g)) (field (matrixField k)) x = 0
  momentum : ∀ x ∈ (domain : Set X), ∀ j : Spatial,
    (∑ i, ∑ l, (matrixField g x)⁻¹ i l * Chart.formD
      (field (matrixField g)) (field (matrixField k)) x (axis i) (axis l) (axis j)) = 0
  hamiltonian : ∀ x ∈ (domain : Set X), Chart.scalarCurvature (field (matrixField g)) x =
    Einstein.ConstraintFields.normSq (matrixField g) (matrixField k) x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cNorm (K : Set X) (m : ℕ) (u : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex m, ⨆ x ∈ K, ‖classicalPartial α.val u x‖ₑ

theorem cNorm_empty (m : ℕ) (u : X → E) : cNorm ∅ m u = 0 := by simp [cNorm]

theorem cNorm_le (K : Set X) (m : ℕ) (a : ℝ) (u : X → E) :
    cNorm K m u ≤ Extension.Classical.holderNorm K m a u := le_self_add

def classicalSize (s : ℕ) (u : X → E) : ℝ≥0∞ :=
  (∑ α : JetIndex s, eLpNorm (classicalPartial α.val u) 2 (vol (B 1)) ^ 2) ^ (1/2 : ℝ)

theorem classicalSize_eq [CompleteSpace E] {u : X → E} {U : Region}
    (hu : ContDiffOn ℝ ∞ u U) (hU : closedBall (0 : X) 1 ⊆ (U : Set X)) (s : ℕ) :
    classicalSize s u = unweightedNorm (B 1) s u := by
  have hc : ContDiffOn ℝ s u (B 1) := (hu.mono
    (Extension.Classical.unitBall_subset.trans hU)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  rw [classicalSize,unweightedNorm,Weighted.unweightedSq]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_congr_ae (Weighted.derivative_classical hc
    (Weighted.mem_indices.mp α.property)),Mixed.derivs_axis]
  rfl

namespace Input

variable (d : Input)

theorem patch : Einstein.ConstraintFields.Patch d.domain (matrixField d.g) (matrixField d.k) :=
  ⟨d.domain.isOpen,fun i j => (Extension.Classical.entry i j).contDiff.comp_contDiffOn d.metric,
    fun i j => (Extension.Classical.entry i j).contDiff.comp_contDiffOn d.second,d.positive,
    fun x _ => (Extension.Classical.mem_Sym _).mp (d.k x).property⟩

theorem ball : (B 1 : Set X) ⊆ d.domain :=
  Extension.Classical.unitBall_subset.trans d.contains

def data : Extension.Classical.Data where
  domain := d.domain
  contains := d.contains
  g := d.g
  k := d.k
  g_smooth := d.metric
  k_smooth := d.second
  positive := d.positive
  trace_zero x hx := (contractions d.patch (d.ball hx)).1.symm.trans (d.maximal x (d.ball hx))
  div_zero x hx := PiLp.ext fun j =>
    (div d.patch (d.ball hx) j).symm.trans (d.momentum x (d.ball hx) j)
  scalar x hx := (scalar d.patch (d.ball hx)).symm.trans
    ((d.hamiltonian x (d.ball hx)).trans (contractions d.patch (d.ball hx)).2)

def η : ℝ≥0∞ :=
  classicalSize 2 (fun x => d.g x - eSym) + classicalSize 1 d.k

theorem orders (s : ℕ) :
    Weighted.MemSobolev (B 1) s (fun x => d.g x - eSym) ∧ Weighted.MemSobolev (B 1) s d.k :=
  ⟨Extension.Classical.finite_ball_data d.contains d.data.perturbation_smooth s,
    Extension.Classical.finite_ball_data d.contains d.second s⟩

theorem eta_eq : d.η = d.data.δ := by
  change classicalSize 2 d.data.perturbation + classicalSize 1 d.k = _
  rw [classicalSize_eq d.data.perturbation_smooth d.contains,classicalSize_eq d.second d.contains]
  rfl

theorem finite : d.η < ⊤ := d.eta_eq.trans_lt d.data.δ_finite

end Input
end Curvature.Initial.Annulus
