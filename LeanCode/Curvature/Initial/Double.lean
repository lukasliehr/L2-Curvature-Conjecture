import Curvature.Initial.Double.Directional
import Curvature.Initial.Double.Tangent

/-!
# Two foliations and their tangential fields

Definition 62.1, `st:initial-dd:setting`. The two regular phases
share one C² metric on a single open set. Frequencies are positive
and the two orders use the same domain and volume.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

structure Data (M : Metric) where
  first : Phase M
  second : Phase M
  frequency : ℝ
  frequency' : ℝ
  positive : 0 < frequency
  positive' : 0 < frequency'

namespace Data
variable {M : Metric} (D : Data M)

def s (x : Ambient) := M.dot x (D.first.N x) (D.second.N x)
def h (x : Ambient) := 1 - D.s x ^ 2
def σ (x : Ambient) := 1 - D.s x
def X (x : Ambient) := D.second.N x - D.s x • D.first.N x
def Y (x : Ambient) := D.first.N x - D.s x • D.second.N x
def δ (x : Ambient) := D.second.theta x - D.first.theta x
def U := {x ∈ M.Ω | 0 < D.h x}
def Φ (x : Ambient) := D.frequency * D.first.u x - D.frequency' * D.second.u x
def Z (x : Ambient) := D.frequency - D.frequency' * D.first.a x * D.s x / D.second.a x

def exchange : Data M :=
  ⟨D.second,D.first,D.frequency',D.frequency,D.positive',D.positive⟩

@[simp] theorem exchange_twice : D.exchange.exchange = D := rfl

theorem s_regular : ContDiffOn ℝ 2 D.s M.Ω :=
  (M.dot_regular.clm_apply D.first.normal_regular).clm_apply D.second.normal_regular

theorem h_regular : ContDiffOn ℝ 2 D.h M.Ω :=
  contDiffOn_const.sub (D.s_regular.pow 2)

theorem open_U : IsOpen D.U :=
  D.h_regular.continuousOn.isOpen_inter_preimage M.open_set isOpen_Ioi

theorem X_regular : ContDiffOn ℝ 2 D.X M.Ω :=
  D.second.normal_regular.sub (D.s_regular.smul D.first.normal_regular)

theorem Y_regular : ContDiffOn ℝ 2 D.Y M.Ω :=
  D.first.normal_regular.sub (D.s_regular.smul D.second.normal_regular)

theorem phase_regular : ContDiffOn ℝ 3 D.Φ M.Ω :=
  (contDiffOn_const.mul D.first.regular).sub (contDiffOn_const.mul D.second.regular)

theorem exchange_s {x : Ambient} (hx : x ∈ M.Ω) : D.exchange.s x = D.s x :=
  M.symmetric hx (D.second.N x) (D.first.N x)

theorem exchange_fields {x : Ambient} (hx : x ∈ M.Ω) :
    D.exchange.X x = D.Y x ∧ D.exchange.Y x = D.X x ∧ D.exchange.h x = D.h x ∧
    D.exchange.σ x = D.σ x ∧ D.exchange.Φ x = -D.Φ x ∧ D.exchange.δ x = -D.δ x := by
  simp only [X,Y,h,σ,D.exchange_s hx]
  exact ⟨rfl,rfl,trivial,trivial,(neg_sub ..).symm,(neg_sub ..).symm⟩

theorem exchange_U : D.exchange.U = D.U := by
  ext x
  exact and_congr_right fun hx => by rw [(D.exchange_fields hx).2.2.1]

end Data
end Curvature.Initial.Double
