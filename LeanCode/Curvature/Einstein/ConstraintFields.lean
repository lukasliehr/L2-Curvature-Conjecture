import Curvature.Einstein.Basic
import Curvature.Geometry.RicciCoordinates
import Curvature.Geometry.DifferentialBianchi.Trace
import Curvature.Weighted.WeakCalculus.Classical
import Curvature.Sobolev.Gradient

/-!
# Vacuum constraints on a spatial coordinate patch

`st:einstein-a:constraints-def`. The open set is arbitrary and the arrays
are total representatives. The smoothness hypotheses are componentwise.
Use the coordinate Ricci tensor already identified with the geometric
trace. The derivative of the second form has its derivative slot first.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Einstein.ConstraintFields

open Sobolev (Domain)
open RicciCoordinates (Γ part axis)

abbrev Field := Domain 3 → Mat 3

/-- Smooth symmetric data, with a positive definite first form.
Positive definiteness of a real matrix already includes symmetry. -/
structure Patch (U : Set (Domain 3)) (h k : Field) : Prop where
  openSet : IsOpen U
  metric : ∀ i j, ContDiffOn ℝ ∞ (fun x => h x i j) U
  second : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) U
  positive : ∀ x ∈ U, (h x).PosDef
  symmetric : ∀ x ∈ U, (k x).IsSymm

def trace (h k : Field) (x : Domain 3) : ℝ :=
  ∑ i, ∑ j, (h x)⁻¹ i j * k x i j

def normSq (h k : Field) (x : Domain 3) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, (h x)⁻¹ i a * (h x)⁻¹ j b * k x i j * k x a b

def covariant (h k : Field) (i l j : Fin 3) (x : Domain 3) : ℝ :=
  part i (fun y => k y l j) x -
    (∑ a, Γ h a i l x * k x a j) - ∑ a, Γ h a i j x * k x l a

def divergence (h k : Field) (j : Fin 3) (x : Domain 3) : ℝ :=
  ∑ i, ∑ l, (h x)⁻¹ i l * covariant h k i l j x

def scalar (h : Field) (x : Domain 3) : ℝ := trace h (RicciCoordinates.ricci h) x

def hamiltonian (h k : Field) (x : Domain 3) := scalar h x + trace h k x ^ 2 - normSq h k x

def momentum (h k : Field) (j : Fin 3) (x : Domain 3) :=
  divergence h k j x - part j (trace h k) x

/-- The two pointwise equations, with no maximality hypothesis. -/
def Vacuum (U : Set (Domain 3)) (h k : Field) : Prop :=
  ∀ x ∈ U, hamiltonian h k x = 0 ∧ ∀ j, momentum h k j x = 0

variable {U : Set (Domain 3)} {h k : Field} {x : Domain 3}

private theorem smooth_array {a : Field}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) U) : ContDiffOn ℝ ∞ a U := by
  let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] Mat 3 :=
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (ha i))

private theorem smooth_part {f : Domain 3 → ℝ} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 3) : ContDiffOn ℝ ∞ (part i f) U :=
  (hf.fderiv_of_isOpen ho (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

namespace Patch

variable (p : Patch U h k)
include p

theorem smooth_metric : ContDiffOn ℝ ∞ h U := smooth_array p.metric

theorem smooth_second : ContDiffOn ℝ ∞ k U := smooth_array p.second

theorem metric₂ : RicciCoordinates.Metric₂ h U :=
  ⟨p.openSet,p.smooth_metric.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
    fun y hy => Matrix.isHermitian_iff_isSymm.mp (p.positive y hy).isHermitian,
    fun y hy => (p.positive y hy).det_pos.ne'⟩

theorem chart : Chart.IsMetricOn (RicciCoordinates.field h) U :=
  RicciCoordinates.chart_metric p.metric₂ p.smooth_metric

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun y => (h y)⁻¹) U := by
  apply p.openSet.contDiffOn_iff.mpr
  intro y hy
  have hu := (p.positive y hy).isUnit
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp y (p.smooth_metric.contDiffAt
    (p.openSet.mem_nhds hy))

theorem inverse_entry (i j : Fin 3) : ContDiffOn ℝ ∞ (fun y => (h y)⁻¹ i j) U :=
  RicciCoordinates.coord_regular p.inverse_smooth i j

theorem christoffel_smooth (a i j : Fin 3) : ContDiffOn ℝ ∞ (Γ h a i j) U := by
  have hΓ := (p.chart.smooth_christoffel.clm_apply
    (contDiffOn_const (c := axis i))).clm_apply (contDiffOn_const (c := axis j))
  exact ((EuclideanSpace.proj a : Domain 3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hΓ).congr
    fun _ hy => RicciCoordinates.Γ_chart p.metric₂ p.smooth_metric hy a i j

theorem trace_smooth : ContDiffOn ℝ ∞ (trace h k) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (p.inverse_entry i j).mul (p.second i j)

theorem normSq_smooth : ContDiffOn ℝ ∞ (normSq h k) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun a _ =>
    ContDiffOn.sum fun b _ =>
      (((p.inverse_entry i a).mul (p.inverse_entry j b)).mul (p.second i j)).mul (p.second a b)

theorem covariant_smooth (i l j : Fin 3) : ContDiffOn ℝ ∞ (covariant h k i l j) U :=
  ((smooth_part p.openSet (p.second l j) i).sub (ContDiffOn.sum fun a _ =>
    (p.christoffel_smooth a i l).mul (p.second a j))).sub (ContDiffOn.sum fun a _ =>
      (p.christoffel_smooth a i j).mul (p.second l a))

theorem divergence_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (divergence h k j) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
    (p.inverse_entry i l).mul (p.covariant_smooth i l j)

theorem ricci_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (fun y => RicciCoordinates.ricci h y i j) U :=
  ((p.chart.smooth_ricci.clm_apply (contDiffOn_const (c := axis i))).clm_apply
    (contDiffOn_const (c := axis j))).congr
    fun _ hy => RicciCoordinates.ricci_chart p.metric₂ p.smooth_metric hy i j

theorem scalar_smooth : ContDiffOn ℝ ∞ (scalar h) U := by
  unfold scalar trace
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (p.inverse_entry i j).mul (p.ricci_smooth i j)

theorem hamiltonian_smooth : ContDiffOn ℝ ∞ (hamiltonian h k) U :=
  (p.scalar_smooth.add (p.trace_smooth.pow 2)).sub p.normSq_smooth

theorem momentum_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (momentum h k j) U :=
  (p.divergence_smooth j).sub (smooth_part p.openSet p.trace_smooth j)

theorem trace_eq (hx : x ∈ U) :
    trace h k x = Chart.metricTrace (RicciCoordinates.field h) (RicciCoordinates.field k) x := by
  rw [p.chart.metricTrace_eq_sum hx (RicciCoordinates.basis 3)]
  simp only [RicciCoordinates.field, RicciCoordinates.gram_form, RicciCoordinates.basis_apply,
    RicciCoordinates.form_axis, trace]

theorem scalar_eq (hx : x ∈ U) :
    scalar h x = Chart.scalarCurvature (RicciCoordinates.field h) x := by
  rw [p.chart.scalar_eq_sum hx (RicciCoordinates.basis 3)]
  simp only [RicciCoordinates.basis_apply, scalar, trace,
    RicciCoordinates.ricci_chart p.metric₂ p.smooth_metric hx]
  rw [RicciCoordinates.field, RicciCoordinates.gram_form]

theorem covariant_eq (hx : x ∈ U) (i l j : Fin 3) :
    covariant h k i l j x = Chart.formD (RicciCoordinates.field h) (RicciCoordinates.field k)
      x (axis i) (axis l) (axis j) := by
  have hn := p.openSet.mem_nhds hx
  have hd := (p.smooth_second.contDiffAt hn).differentiableAt (by simp)
  have he := ((RicciCoordinates.field_regular p.smooth_second).contDiffAt hn).differentiableAt
    (by simp)
  have hc (a : Fin 3) :
      Chart.christoffel (RicciCoordinates.field h) x (axis i) (axis a) =
        ∑ r, Γ h r i a x • axis r := by
    conv_lhs => rw [← (RicciCoordinates.basis 3).sum_repr
      (Chart.christoffel (RicciCoordinates.field h) x (axis i) (axis a))]
    simp only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,
      RicciCoordinates.Γ_chart p.metric₂ p.smooth_metric hx]
  rw [covariant, Chart.formD_apply he, RicciCoordinates.field_derivative hd he,
    RicciCoordinates.part_coord hd, hc l, hc j]
  simp only [RicciCoordinates.field,map_sum,map_smul,sum_apply,smul_apply,
    RicciCoordinates.form_axis,smul_eq_mul,RicciCoordinates.grad]
  exact sub_sub _ _ _

theorem divergence_eq (hx : x ∈ U) (j : Fin 3) :
    divergence h k j x = ∑ i, ∑ l, (h x)⁻¹ i l *
      Chart.formD (RicciCoordinates.field h) (RicciCoordinates.field k)
        x (axis i) (axis l) (axis j) := by
  simp only [divergence, p.covariant_eq hx]

end Patch

/-- All classical partials, including the empty one, in local L² and
in their Cartesian weak test identities. -/
def WeakEntries (V : Weighted.Region) (f : Domain 3 → ℝ) : Prop :=
  ∀ α : Sobolev.MultiIndex 3,
    Sobolev.HasWeakPartial V α f (Mixed.derivs Sobolev.axis α f) ∧
      Weighted.LocalL2 V (Mixed.derivs Sobolev.axis α f)

theorem weakEntries_of_smooth {f : Domain 3 → ℝ} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    WeakEntries ⟨U,ho⟩ f := by
  intro α
  rw [Mixed.derivs_axis]
  exact Sobolev.classical_weak (U := ⟨U,ho⟩)
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) α le_rfl

theorem WeakEntries.localL2 {V : Weighted.Region} {f : Domain 3 → ℝ}
    (hw : WeakEntries V f) : Weighted.LocalL2 V f := by
  simpa only [Mixed.derivs_zero] using (hw 0).2

theorem WeakEntries.first {V : Weighted.Region} {f : Domain 3 → ℝ}
    (hw : WeakEntries V f) (i : Fin 3) :
    Sobolev.HasWeakDeriv volume V [axis i] f (part i f) ∧ Weighted.LocalL2 V (part i f) := by
  have he := hw (Pi.single i 1)
  have hx : Sobolev.coordinateDirections (Pi.single i 1) = [Sobolev.axis i] :=
    List.perm_singleton.mp (Sobolev.single_coordinate_perm i).symm
  rw [Sobolev.HasWeakPartial,Mixed.derivs_axis,hx] at he
  exact he

namespace Patch

variable (p : Patch U h k)

/-- All differentiated factors in the formulas, including the derivatives
of the connection that occur in the coordinate curvature tensor. -/
theorem weak_factors :
    (∀ i j, WeakEntries ⟨U,p.openSet⟩ (fun x => h x i j)) ∧
    (∀ i j, WeakEntries ⟨U,p.openSet⟩ (fun x => k x i j)) ∧
    (∀ a i j, WeakEntries ⟨U,p.openSet⟩ (Γ h a i j)) ∧
    WeakEntries ⟨U,p.openSet⟩ (trace h k) :=
  ⟨fun i j => weakEntries_of_smooth _ (p.metric i j),
    fun i j => weakEntries_of_smooth _ (p.second i j),
    fun a i j => weakEntries_of_smooth _ (p.christoffel_smooth a i j),
    weakEntries_of_smooth _ p.trace_smooth⟩

/-- The inverse entries, Ricci entries and individual quadratic products
in the connection and covariant derivative formulas. -/
theorem weak_coefficients :
    (∀ i j, WeakEntries ⟨U,p.openSet⟩ (fun x => (h x)⁻¹ i j)) ∧
    (∀ i j, WeakEntries ⟨U,p.openSet⟩ (fun x => RicciCoordinates.ricci h x i j)) ∧
    (∀ a i j b r s, WeakEntries ⟨U,p.openSet⟩ (fun x => Γ h a i j x * Γ h b r s x)) ∧
    ∀ a i j l r, WeakEntries ⟨U,p.openSet⟩ (fun x => Γ h a i j x * k x l r) :=
  ⟨fun i j => weakEntries_of_smooth _ (p.inverse_entry i j),
    fun i j => weakEntries_of_smooth _ (p.ricci_smooth i j),
    fun a i j b r s => weakEntries_of_smooth _
      ((p.christoffel_smooth a i j).mul (p.christoffel_smooth b r s)),
    fun a i j l r => weakEntries_of_smooth _ ((p.christoffel_smooth a i j).mul (p.second l r))⟩

/-- All contracted terms in the two constraint equations. -/
theorem weak_terms :
    WeakEntries ⟨U,p.openSet⟩ (scalar h) ∧ WeakEntries ⟨U,p.openSet⟩ (normSq h k) ∧
    (∀ i l j, WeakEntries ⟨U,p.openSet⟩ (covariant h k i l j)) ∧
    (∀ j, WeakEntries ⟨U,p.openSet⟩ (divergence h k j)) ∧
    WeakEntries ⟨U,p.openSet⟩ (hamiltonian h k) ∧
    ∀ j, WeakEntries ⟨U,p.openSet⟩ (momentum h k j) :=
  ⟨weakEntries_of_smooth _ p.scalar_smooth,weakEntries_of_smooth _ p.normSq_smooth,
    fun i l j => weakEntries_of_smooth _ (p.covariant_smooth i l j),
    fun j => weakEntries_of_smooth _ (p.divergence_smooth j),
    weakEntries_of_smooth _ p.hamiltonian_smooth,
    fun j => weakEntries_of_smooth _ (p.momentum_smooth j)⟩

end Patch

end Curvature.Einstein.ConstraintFields
