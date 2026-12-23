import Curvature.LowReference.Forcing.Forcing
import Curvature.LowReference.Forcing.LapseFields
import Curvature.LowReference.Prefix.Remainder
import Curvature.Optical.ClosedData.Germs
import Curvature.Recovery.Budgets.Entries
import Curvature.Recovery.WordLinear

/-!
# The reference product of a normal record

For Lemma `st:fd179-1:lapse`. The framed product of the collar data, the normalized potential in
mixed indices and the two signed phases of a normal record form one reference product. The matrices
of its potential and of the remainder `A - curl B` are described by the independent lowered entries
`B` and `E₀` of the record. The hypotheses of the lemma are the source bound of every independent
entry of the potential, the bounds of `Φ₁₂(S)` and `Φ₄(S)` and the pointwise bound of `A₀`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.NormalRecord.Record

open Aggregation.CapInputs (hilbertModel)
open Bel (ChartPoint)
open Connection (Mat lower)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.Lapse.Framed (incl_slab len)
open Optical.NormalizedPhase.Interval
open Recovery (curlError matrices)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₂" => hilbertModel

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The product of a normal record with its frame, its normalized potential in mixed indices and its
two signed phases. -/
def reference : Recovery.Budgets.ReferenceProduct N.S where
  jet := N.jetData
  phases := N.phases
  potential i z := lower (N.potentialMatrix i z)
  smooth i α β _ hz := Coarea.ExtendsAt.germ_iff.mpr (Coulomb.Window.Cap.germ N.length.1 isOpen_univ
    (contDiffOn_const.mul (N.potentialMatrix_smooth i α β)) hz)
  normalized := N.jetData_potential

/-- The hypotheses of `st:fd179-1:lapse` with the constant `C_A`, where `m = Mε`. The length of `A₀`
is the one of its independent lowered entries. -/
structure LapseInput (CA : ℝ) : Prop where
  /-- `‖□U‖_𝔉 + ‖□U‖_{L²_tL⁶} ≤ C_A m²` for every independent entry `U = (B_l)_{αβ}`, where the
  element `F = □U` of `𝔉` has the memberships and the splitting of `st:fd180-2:forcing` -/
  source : ∀ (l : Fin 3) (q : Pair), ∃ F, N.ForcingEntry l q.val.1 q.val.2 F ∧
    N.sourceSize F + N.datum.framed.mixed 2 6 (fun _ : Unit => N.waveEntry l q.val.1 q.val.2) ≤
      ENNReal.ofReal (CA * N.q.m ^ 2)
  /-- `Φ₁₂(S) ≤ C_A m` -/
  b12 : N.datum.R.Φ N.length.1 le_rfl (some .b12) ≤ ENNReal.ofReal (CA * N.q.m)
  /-- `Φ₄(S) ≤ C_A M m²` -/
  b4 : N.datum.R.Φ N.length.1 le_rfl (some .b4) ≤ ENNReal.ofReal (CA * μ.M * N.q.m ^ 2)
  /-- `sup_{t,x} |A₀(t,x)| ≤ C_A m²` -/
  sup : ∀ z ∈ slab N.S, len N.datum.framed.pairs₀ z ≤ CA * N.q.m ^ 2

/-- The matrices of the potential are described by the independent lowered entries of the record. -/
theorem potential_lowered : N.jetData.Lowered N.reference.entries.B N.potentials where
  skew := N.reference.entries.skew
  smooth := N.potential_labels
  entry := funext fun q => funext fun a =>
    (congrArg (fun M : Mat => M a.2.val.1 a.2.val.2)
      (lower_lower (N.potentialMatrix a.1 (incl q)))).trans
        (N.potentialMatrix_pair a.1 a.2 (incl q))

/-- The matrices of `A - curl B` are described by the array `E₀` of the record. -/
theorem remainder_lowered : N.jetData.Lowered
    (N.reference.entries.error N.jetData.euclidean) N.remainder where
  skew := N.reference.entries.skew_error N.jetData.euclidean
  smooth a := (N.datum.framed.pairs_smooth a).sub
    (curlArray_smooth (N.datum.framed.d_smooth N.potential_labels) a)
  entry := by
    funext q a
    have h₁ := congrFun (congrFun N.jetData.spatial_lowered.entry q) a
    have h₂ (m l : Fin 3) : Connection.sign a.2.val.1 *
        N.jetData.euclidean.d (fun x => N.reference.entries.B l x a.2.val.1 a.2.val.2) q m =
          N.datum.framed.d N.potentials (m,l,a.2) (incl q) := by
      have h := N.jetData.restrict_derivative (N.potential_labels (l,a.2)) m.succ q
      refine Eq.trans ?_ h
      have hs : SmoothScalar A₂ fun x => N.reference.entries.B l x a.2.val.1 a.2.val.2 :=
        N.reference.entries.smooth l _ _
      refine (Recovery.dW_const_mul (C := N.jetData.euclidean) (W := [m])
        (Connection.sign a.2.val.1) hs q).symm.trans ?_
      exact congrArg (fun f => Connection.D A₂ (N.jetData.euclidean.e m.succ) f q)
        (funext fun x => congrFun (congrFun N.potential_lowered.entry x) (l,a.2))
    change Connection.sign a.2.val.1 * (N.jetData.euclidean.A a.1.succ q a.2.val.1 a.2.val.2 -
      N.reference.entries.curl N.jetData.euclidean a.1 q a.2.val.1 a.2.val.2) = _
    rw [mul_sub,Cartan.Potential.curl_entry,Finset.mul_sum]
    refine congrArg₂ (· - ·) h₁ (Finset.sum_congr rfl fun m _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm]
    exact congrArg (WeylArray.epsilon a.1 m l * ·) (h₂ m l)

end Curvature.NormalRecord.Record
