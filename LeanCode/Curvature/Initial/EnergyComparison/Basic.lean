import Curvature.Initial.MetricCoefficients
import Curvature.FIO.Spectral.Spaces
import Curvature.FIO.Homogeneous

/-!
# The four energy norms

In `st:active-inverse:selected:metric`, a second derivative is
represented by its gradient on real scalar tests. In the covariant
case the sum of the Hessian and connection terms is required to
represent that gradient only locally. No global integrability of
the sum is built into the definition.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.EnergyComparison
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open FIO (Scalar)
open FIO.Spectral (Energy)
open FIO.Homogeneous (Dot Hessian Partials)
open Sobolev (L2Class axis Gradient HasWeakGradient HasWeakDeriv S₃)
open MetricCoefficients (One Two Gamma Gamma_mul scalarNorm oneNorm twoNorm)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field}

abbrev Covectors := L2Class 3 One
abbrev Tensors := L2Class 3 Two

/-- An empty collection of representatives has cost infinity. -/
def cost {V : Type*} (P : V → Prop) (n : V → ℝ≥0∞) := ⨅ v, ⨅ _ : P v, n v

theorem cost_eq {V : Type*} {P : V → Prop} (n : V → ℝ≥0∞) {v : V} (hv : P v)
    (hu : ∀ w, P w → v = w) : cost P n = n v := by
  apply le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl))
  exact le_iInf fun w => le_iInf fun hw => (congrArg n (hu w hw)).le

theorem cost_empty {V : Type*} {P : V → Prop} (n : V → ℝ≥0∞) (hp : ¬∃ v, P v) :
    cost P n = ⊤ :=
  top_unique (le_iInf fun v => le_iInf fun hv => (hp ⟨v,hv⟩).elim)

theorem cost_finite {V : Type*} {P : V → Prop} {n : V → ℝ≥0∞} (hn : ∀ v, n v < ⊤) :
    cost P n < ⊤ ↔ ∃ v, P v := by
  constructor
  · intro ht
    by_contra he
    rw [cost_empty n he] at ht
    exact lt_irrefl _ ht
  · rintro ⟨v,hv⟩
    exact (iInf_le_of_le v (iInf_le_of_le hv le_rfl)).trans_lt (hn v)

def Weak {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : L2Class 3 V) (Y : L2Class 3 (Gradient 3 V)) := HasWeakGradient ⊤ F Y

def connection (g : Field) (F : X → One) (x : X) := Gamma_mul g x (F x)

def Covariant (g : Field) (F : Covectors) (H : Tensors) :=
  HasWeakGradient ⊤ F (⇑H + connection g F)

def E (z : Energy) := ‖z.fst.gradient‖ₑ + ‖z.snd‖ₑ

def Eg (g : Field) (z : Energy) := oneNorm g z.fst.gradient + scalarNorm g z.snd

def second (F : Covectors) := cost (Weak F) (fun Y => ‖Y‖ₑ)

def first (v : Scalar) := cost (Weak v) (fun P => ‖P‖ₑ)

def metricSecond (g : Field) (F : Covectors) :=
  cost (Covariant g F) (fun H => twoNorm g H)

def metricFirst (g : Field) (v : Scalar) :=
  cost (Weak v) (fun P => oneNorm g P)

def D (z : Energy) := second z.fst.gradient + first z.snd

def Dg (g : Field) (z : Energy) := metricSecond g z.fst.gradient + metricFirst g z.snd

theorem E_eq (z : Energy) : E z = ‖z‖ₑ := by
  rw [E,← ofReal_norm,← ofReal_norm,← ofReal_norm,FIO.Spectral.energy_norm,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]

theorem weak_unique {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : L2Class 3 V} {Y : L2Class 3 (Gradient 3 V)} (hY : Weak F Y)
    (Z : L2Class 3 (Gradient 3 V)) (hZ : Weak F Z) : Y = Z := by
  have he := HasWeakGradient.unique hY hZ
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  exact Lp.ext he

theorem covariant_unique {F : Covectors} {H : Tensors} (hH : Covariant g F H)
    (T : Tensors) (hT : Covariant g F T) : H = T := by
  have he := HasWeakGradient.unique hH hT
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  apply Lp.ext
  filter_upwards [he] with x hx
  exact add_right_cancel (show H x + connection g F x = T x + connection g F x from hx)

theorem first_eq {v : Scalar} {Y : Covectors} (hy : Weak v Y) : first v = ‖Y‖ₑ :=
  cost_eq _ hy (weak_unique hy)

theorem second_eq {F : Covectors} {Y : Tensors} (hy : Weak F Y) : second F = ‖Y‖ₑ :=
  cost_eq _ hy (weak_unique hy)

theorem metricFirst_eq (g : Field) {v : Scalar} {Y : Covectors} (hy : Weak v Y) :
    metricFirst g v = oneNorm g Y :=
  cost_eq _ hy (weak_unique hy)

theorem metricSecond_eq {F : Covectors} {H : Tensors} (hh : Covariant g F H) :
    metricSecond g F = twoNorm g H :=
  cost_eq _ hh (covariant_unique hh)

end Curvature.Initial.EnergyComparison
