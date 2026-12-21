import Curvature.Initial.ForcedStrip.Angular.Mixed
import Curvature.Initial.ForcedStrip.Angular.Unit

/-!
# Both variations of the lapse source

Lemmas 49.13 and 49.17 (`st:initial-angular:first-variation-lemma`,
`st:initial-angular:second-lemma`). The ambient frame and the Ricci
form stay fixed. For the differentiated k term, commute each angular
derivative past the spatial differential before varying its normal slot.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)
open Continuity (frame)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : ℝ → E} {u v z : E}

theorem germ (hf : Jet f u v z) (he : h =ᶠ[𝓝 0] f) : Jet h u v z :=
  ⟨hf.smooth.congr_of_eventuallyEq he,he.eq_of_nhds.trans hf.value,
    hf.first.congr_of_eventuallyEq he,hf.second.congr_of_eventuallyEq he.deriv⟩

theorem one (hf : Jet f u v z) : iteratedDeriv 1 f 0 = v := by
  rw [iteratedDeriv_one,hf.first.deriv]

theorem two (hf : Jet f u v z) : iteratedDeriv 2 f 0 = z := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,hf.second.deriv]

theorem mul {f h : ℝ → ℝ} {u v z p q r : ℝ} (hf : Jet f u v z) (hh : Jet h p q r) :
    Jet (fun t => f t * h t) (u*p) (v*p+u*q) (z*p+2*v*q+u*r) := hf.smul hh

theorem square {f : ℝ → ℝ} {u v z : ℝ} (hf : Jet f u v z) :
    Jet (fun t => f t * f t) (u*u) (2 * (u*v)) (2 * (v*v) + 2 * (u*z)) := by
  convert hf.mul hf using 1 <;> ring

end Jet

namespace Phase

variable (F : Phase) (g k : Field) (w : Sphere) (d : Direction w)

def kNN (x : Ambient) := form (k x) (F.N g w x) (F.N g w x)

def kNW (x : Ambient) := form (k x) (F.N g w x) (F.W w g d x)

def kWWNZ (x : Ambient) :=
  form (k x) (F.W w g d x) (F.W w g d x) + form (k x) (F.N g w x) (F.Z w g d x)

def δnormalK (i : ℕ) (x : Ambient) :=
  iteratedDeriv i (fun t => F.nScalar g (d.arc t) (F.kNN g k (d.arc t)) x) 0

def δsource (i : ℕ) (x : Ambient) :=
  iteratedDeriv i (fun t => F.source g (d.arc t) k x) 0

end Phase

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} {f : Ambient → ℝ}

namespace Datum

variable (H : Datum T CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)
include H hx

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "Dₓ" => fderivWithin ℝ

theorem theta_sq_jet :
    Jet (fun t => F.normThetaSq g (d.arc t) x) (F.normThetaSq g w x)
      (2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1) x)
      (2 * Phase.pairTwo g (F.δtheta w g d 1) (F.δtheta w g d 1) x +
        2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 2) x) := by
  have hh := Jet.sum fun i => Jet.sum fun j =>
    (H.theta_jet d hx (frame (g x) i) (frame (g x) j)).square
  simp only [Finset.sum_add_distrib] at hh
  simpa only [F.theta_sq_pair H.ambient.data.positive,Phase.pairTwo,Finset.mul_sum] using hh

theorem ricci_jet :
    let R := Chart.ricci (field g) x
    Jet (fun t => R (F.N g (d.arc t) x) (F.N g (d.arc t) x))
      (R (N x) (N x)) (2 * R (N x) (W x)) (2 * R (W x) (W x) + 2 * R (N x) (Z x)) := by
  intro R
  have hg : RicciCoordinates.Metric₂ g univ :=
    ⟨isOpen_univ,H.ambient.data.metric.contDiffOn.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
      fun y _ => H.ambient.data.metric_symm y,fun y _ => (H.ambient.data.positive y).det_pos.ne'⟩
  have hs : ∀ X Y, R X Y = R Y X :=
    (RicciCoordinates.chart_metric hg H.ambient.data.metric.contDiffOn).ricci_symm (mem_univ x)
  have hh := (H.normal_jet d hx).bilinear (H.normal_jet d hx) R
  rw [hs (W x) (N x),hs (Z x) (N x),smul_eq_mul] at hh
  convert hh using 1 <;> ring

private theorem kNN_slots :
    Dₓ (F.variation w d (F.kNN g k) 1) (F.S w) x =
      (2:ℝ) • Dₓ (F.kNW g k w d) (F.S w) x ∧
    Dₓ (F.variation w d (F.kNN g k) 2) (F.S w) x =
      (2:ℝ) • Dₓ (F.kWWNZ g k w d) (F.S w) x := by
  have he (y) (hy : y ∈ F.inside w) :=
    (H.joint_kNN.jet d H.inverse hy).eq
      (H.normal_quadratic d hy (k y) (H.ambient.data.symm y)) .rfl
  have h₁ : F.variation w d (F.kNN g k) 1 =ᶠ[𝓝 x] (2:ℝ) • F.kNW g k w d := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy using (he y hy).1
  have h₂ : F.variation w d (F.kNN g k) 2 =ᶠ[𝓝 x] (2:ℝ) • F.kWWNZ g k w d := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy
    exact (he y hy).2.trans (mul_add _ _ _).symm
  rw [h₁.fderivWithin_eq_of_nhds,h₂.fderivWithin_eq_of_nhds,
    fderivWithin_const_smul_field _ (F.unique w x hx.1),
    fderivWithin_const_smul_field _ (F.unique w x hx.1)]
  exact ⟨rfl,rfl⟩

theorem normalK_jet :
    Jet (fun t => F.nScalar g (d.arc t) (F.kNN g k (d.arc t)) x)
      (F.nScalar g w (F.kNN g k w) x)
      (Dₓ (F.kNN g k w) (F.S w) x (W x) + 2 * F.nScalar g w (F.kNW g k w d) x)
      (Dₓ (F.kNN g k w) (F.S w) x (Z x) + 4 * Dₓ (F.kNW g k w d) (F.S w) x (W x) +
        2 * F.nScalar g w (F.kWWNZ g k w d) x) := by
  have hj : JointRegular F (F.kNN g k) := H.joint_kNN
  have hh := (hj.differential_jet H d hx).apply (H.normal_jet d hx)
  obtain ⟨h₁,h₂⟩ := H.kNN_slots d hx
  rw [h₁,h₂] at hh
  simp only [smul_apply,smul_eq_mul] at hh
  simp only [F.nScalar_eq H.ambient.data.positive]
  convert hh using 1 <;> ring

theorem first_normalK :
    F.δnormalK g k w d 1 x =
      Dₓ (F.kNN g k w) (F.S w) x (W x) + 2 * F.nScalar g w (F.kNW g k w d) x :=
  (H.normalK_jet d hx).one

theorem second_normalK :
    F.δnormalK g k w d 2 x =
      Dₓ (F.kNN g k w) (F.S w) x (Z x) + 4 * Dₓ (F.kNW g k w d) (F.S w) x (W x) +
        2 * F.nScalar g w (F.kWWNZ g k w d) x := (H.normalK_jet d hx).two

theorem source_jet :
    let R := Chart.ricci (field g) x
    Jet (fun t => F.source g (d.arc t) k x) (F.source g w k x)
      (2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1) x +
        F.δnormalK g k w d 1 x + 2 * R (N x) (W x))
      (2 * Phase.pairTwo g (F.δtheta w g d 1) (F.δtheta w g d 1) x +
        2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 2) x +
        F.δnormalK g k w d 2 x + 2 * R (W x) (W x) + 2 * R (N x) (Z x)) := by
  intro R
  rw [H.first_normalK d hx,H.second_normalK d hx,add_assoc _ (2 * R (W x) (W x))]
  exact ((H.theta_sq_jet d hx).add (H.normalK_jet d hx)).add (H.ricci_jet d hx)

end Datum
end Curvature.Initial.ForcedStrip
