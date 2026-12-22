import Curvature.Initial.IncomingMultipliers.Generation

/-!
# The finite list of graph entries

Lemma 53.22 (`st:fd067-2:incoming`). The gap and drift entries
use their small pointwise bounds before applying the second test.
Taking an upper bound over this fixed finite list gives one
constant for all graph coefficients.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


inductive Entry
  | metric (i j : Fin 3)
  | inverse (i j : Fin 3)
  | tangent (i : Fin 2) (j : Fin 3)
  | gamma (i j : Fin 2)
  | gammaInv (i j : Fin 2)
  | rho
  | rhoInv
  | lapse
  | lapseInv
  | gap (i j : Fin 2)
  | drift (i : Fin 2)
  deriving DecidableEq, Fintype

namespace Entry
open State (read tilt gram)
open Parabolic.Graph (horizontal)
open RicciCoordinates (coord)
open Slice (samples)

def value : Entry → State → ℝ
  | .metric i j => fun z => read z i j
  | .inverse i j => fun z => (read z)⁻¹ i j
  | .tangent i j => fun z => State.tangent i z j
  | .gamma i j => fun z => gram z i j
  | .gammaInv i j => fun z => (gram z)⁻¹ i j
  | .rho => fun z => √(gram z).det
  | .rhoInv => fun z => (√(gram z).det)⁻¹
  | .lapse => State.lapse
  | .lapseInv => fun z => (State.lapse z)⁻¹
  | .gap i j => fun z => ((gram z)⁻¹ - 1) i j
  | .drift i => fun z => (State.lapse z • horizontal (State.normal z)) i

def small : Entry → Bool
  | .gap .. | .drift .. => true
  | _ => false

variable {A B : ℝ} (m : Entry)

def factor (s : Slice A B) : ℝ := if m.small then (samples A B).t s else 1

theorem factor_le (s : Slice A B) : (samples A B).t s ≤ m.factor s := by
  rw [factor]
  split
  · exact le_rfl
  · exact (samples A B).small s

theorem regular : Smooth (samples A B) m.value := by
  intro z hz
  cases m with
  | metric i j => exact ((coord i j).contDiff.comp read.contDiff).contDiffAt
  | inverse i j => exact (coord i j).contDiff.contDiffAt.comp z (State.inverse_smooth hz)
  | tangent i j => exact Slice.tangent_smooth (A := A) (B := B) i j z hz
  | gamma i j => exact ((coord i j).contDiff.comp State.gram_smooth).contDiffAt
  | gammaInv i j => exact (coord i j).contDiff.contDiffAt.comp z (State.gram_inverse_smooth hz)
  | rho => exact State.density_smooth hz
  | rhoInv => exact (State.density_smooth hz).inv (Real.sqrt_pos.mpr (State.gram_pos hz).det_pos).ne'
  | lapse => exact State.lapse.contDiff.contDiffAt
  | lapseInv => exact State.lapse.contDiff.contDiffAt.inv (State.positive hz).2.ne'
  | gap i j =>
    exact (coord i j).contDiff.contDiffAt.comp z ((State.gram_inverse_smooth hz).sub contDiffAt_const)
  | drift i =>
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z
      (State.lapse.contDiff.contDiffAt.smul
        (horizontal.contDiff.contDiffAt.comp z (State.normal_smooth hz)))

theorem sup :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Slice A B) y, |m.value (s.z y)| ≤ K * m.factor s := by
  by_cases he : m.small = false
  · obtain ⟨K,hK,hb⟩ := (regular (A := A) (B := B) m).sup
    refine ⟨K,hK,fun s y => ?_⟩
    rw [factor,he,if_neg (by decide : false ≠ true),mul_one]
    exact hb s y
  refine ⟨|B|,abs_nonneg _,fun s y => ?_⟩
  have ht := mul_le_mul_of_nonneg_right (le_abs_self B) ((samples A B).pos s)
  cases m with
  | gap i j =>
    let G := IncomingCoefficients.A s.g s.f (s.atPoint y)
    exact (ConnectionTrace.matrix_entry G i j).trans ((opNorm_le_frobenius G).trans
      ((s.coefficients.A_le _ (s.inside y)).trans ht))
  | drift i =>
    let V := IncomingCoefficients.B s.g s.f s.dt (s.atPoint y)
    exact (PiLp.norm_apply_le V i).trans ((s.coefficients.B_le _ (s.inside y)).trans ht)
  | _ => exact (he rfl).elim

theorem bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : Slice A B,
      Bound (fun y => m.value (s.z y)) (K * m.factor s) (K * (samples A B).t s) :=
  Slice.generated.result m.regular m.factor_le m.sup

theorem common (A B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m : Entry) (s : Slice A B),
      Bound (fun y => m.value (s.z y)) (K * m.factor s) (K * (samples A B).t s) := by
  choose L _ hL using fun m => bound (A := A) (B := B) m
  obtain ⟨K,hK⟩ := Finite.bddAbove_range L
  refine ⟨max 1 K,le_max_left ..,fun m s => ?_⟩
  have hu := (hK (mem_range_self m)).trans (le_max_right (1:ℝ) K)
  have ht := (samples A B).pos s
  exact (hL m s).enlarge (mul_le_mul_of_nonneg_right hu (ht.trans (m.factor_le s)))
    (mul_le_mul_of_nonneg_right hu ht)

end Entry
end Curvature.Initial.IncomingMultipliers
