import Curvature.Hilbert.NFLapse.Pointwise
import Curvature.Hilbert.RoughEnergy

/-!
# L² induction for all positive lapse derivatives

Every step invokes rough energy with both L² inputs already
finite. The one packet controlling all earlier orders is fixed
throughout this induction.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert
open Tensor (Field RegularOn covariantDerivative)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)
    (t : ℝ) (ht : t ∈ Icc a b)
local notation "μ" => volumeMeasure (F.metric t ht)

open Commuted (jet)
set_option maxHeartbeats 650000

variable {m j : ℕ}

theorem rough_two (hm : m < j) {B : Fin m → ℝ} (hB : ∀ i, 0 ≤ B i)
    (h : ∀ i : Fin m, (F.metric t ht).tensorL2 (jet (F.metric t ht) (F.n t) (i.val+1)) ≤
      ENNReal.ofReal (B i)) :
    (F.metric t ht).tensorL2 (rough (F.metric t ht) (jet (F.metric t ht) (F.n t) m)) ≤
      ENNReal.ofReal (height (point F.S (F.Q j)) (F.Q j) m B) := by
  let P := point F.S (F.Q j)
  have hp : 0 ≤ P := point_nonneg F.S_nonneg (F.Q_nonneg _)
  have hn (i : Fin m) : Budget μ (F.nLength t ht (i.val+1)) (B i) :=
    ⟨hB i,continuousOn_univ.mp ((F.metric t ht).tensorNorm_regularOn
      (Commuted.jet_regular (F.metric t ht) (F.n_smooth t ht) _)),h i⟩
  have ha := Budget.sum Finset.univ
    (f := fun (i : Fin m) x => (m.choose (i.val+1) : ℝ) *
      ((2:ℝ)^(m-(i.val+1)) * P^2 * F.nLength t ht (i.val+1) x))
    (A := fun i => (m.choose (i.val+1) : ℝ) * ((2:ℝ)^(m-(i.val+1)) * P^2 * B i))
    (fun i _ => ((hn i).scale (by positivity)).scale (by positivity))
  have hc := Budget.sum Finset.univ
    (f := fun (i : Fin m) x => 9 * P * F.nLength t ht ((Fin.rev i).val+1) x)
    (A := fun i => 9 * P * B (Fin.rev i))
    (fun i _ => (hn (Fin.rev i)).scale (by positivity))
  exact (((F.V_budget t ht hm).add ha).add (hc.scale (Commuted.constant_nonneg m))).dominate
    (f := fun x => (F.metric t ht).tensorNorm
      (rough (F.metric t ht) (jet (F.metric t ht) (F.n t) m) x))
    (fun _ => Real.sqrt_nonneg _) (F.lapse_rough t ht hm)

theorem n_two_le (hm : 1 ≤ m) (hj : m ≤ j) :
    (F.metric t ht).tensorL2 (jet (F.metric t ht) (F.n t) m) ≤
      ENNReal.ofReal (lapseTwo F.S (F.Q j) m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 =>
      rw [lapseTwo]
      exact (F.n_one t ht).trans (ENNReal.ofReal_le_ofReal (F.Q_mono (Nat.zero_le _)))
    | m+2 =>
      rw [lapseTwo,Commuted.jet_succ]
      have hR := F.rough_two t ht (show m+1 < j from hj)
        (B := fun i => lapseTwo F.S (F.Q j) (i.val+1))
        (fun i => lapseTwo_nonneg _ (F.Q_nonneg _) _)
        (fun i => ih (i.val+1) (by omega) (by omega) (by omega))
      exact (F.ends t ht).rough_energy_le
        (Commuted.jet_regular (F.metric t ht) (F.n_smooth t ht) (m+1))
        (ih (m+1) (by omega) (by omega) (by omega)) hR

theorem n_two (hj : 1 ≤ j) :
    (F.metric t ht).tensorL2 (jet (F.metric t ht) (F.n t) j) ≤
      ENNReal.ofReal (lapseTwo F.S (F.Q j) j) :=
  F.n_two_le t ht hj le_rfl

theorem n_two_finite (hj : 1 ≤ j) :
    (F.metric t ht).tensorL2 (jet (F.metric t ht) (F.n t) j) < ⊤ :=
  (F.n_two t ht hj).trans_lt ENNReal.ofReal_lt_top

end Family
end Curvature.ClassicalLapse
