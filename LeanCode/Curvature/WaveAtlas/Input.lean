import Curvature.WaveAtlas.Input.Charts
import Curvature.Einstein.ConstraintFields

/-!
# Input to the common collar construction

Definition `st:fd203-3:input`. The manifold, original charts and
extensions are fixed before the choice of family. A family may be
empty. The full-domain mixed and higher estimates are for the same
two tensors on the same labels at every order.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X metricMatrix)
open Weighted (unweightedNorm exterior)
open Einstein.ConstraintFields (Field)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

def higherSize (V : Weighted.Region) (c : OpenPartialHomeomorph Y X)
    (g k : BilinearField S Y) (j : ℕ) :=
  unweightedNorm V j (derivative c g) + unweightedNorm V j (array c k)

def Bstar (B : ℕ → ℝ) := (Finset.range 13).sup' (by simp) B

theorem le_Bstar (B : ℕ → ℝ) {j : ℕ} (hj : j ≤ 12) : B j ≤ Bstar B :=
  Finset.le_sup' B (Finset.mem_range.mpr (by omega))

structure Cutoffs (L : Layout Y r R N) where
  χ : L.Patches → X → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (χ i)
  range : ∀ i x, χ i x ∈ Icc (0:ℝ) 1
  one : ∀ i, ∀ x ∈ Domains.O r R i, χ i x = 1
  core : ∀ j, HasCompactSupport (χ (some j)) ∧
    tsupport (χ (some j)) ⊆ Domains.D r R (some j)
  radial : ∀ x y, ‖x‖ = ‖y‖ → χ none x = χ none y
  zero : ∀ x, ‖x‖ ≤ R + r/8 → χ none x = 0

namespace Cutoffs
variable (C : Cutoffs L)

def first (g : BilinearField S Y) (i : L.Patches) : Field :=
  1 + C.χ i • (metricMatrix (L.θ i) g - 1)

def second (k : BilinearField S Y) (i : L.Patches) : Field :=
  C.χ i • metricMatrix (L.θ i) k

theorem agree (g k : BilinearField S Y) (i : L.Patches) {x : X} (hx : x ∈ Domains.O r R i) :
    C.first g i x = metricMatrix (L.θ i) g x ∧ C.second k i x = metricMatrix (L.θ i) k x := by
  change 1 + C.χ i x • (metricMatrix (L.θ i) g x - 1) = _ ∧
    C.χ i x • metricMatrix (L.θ i) k x = _
  rw [C.one i x hx,one_smul,one_smul,add_comm,sub_add_cancel]
  exact ⟨rfl,rfl⟩

theorem support (i : L.Patches) : tsupport (C.χ i) ⊆ Domains.D r R i := by
  cases i with
  | some j => exact (C.core j).2
  | none =>
    have hh : tsupport (C.χ none) ⊆ {x | R+r/8 ≤ ‖x‖} := by
      exact closure_minimal (fun x hx => le_of_not_gt fun h => hx (C.zero x h.le))
        (isClosed_le continuous_const continuous_norm)
    exact fun _ hx => lt_of_lt_of_le (by linarith [L.r_mem.1] : R < R+r/8) (hh hx)

theorem outside (g k : BilinearField S Y) (i : L.Patches) {x : X} (hx : x ∉ Domains.D r R i) :
    C.first g i x = 1 ∧ C.second k i x = 0 := by
  have he : C.χ i x = 0 := by
    by_contra hn
    exact hx (C.support i (subset_tsupport _ hn))
  simp [first,second,he]

theorem constant (i : L.Patches) : ∃ c : ℝ, ∀ x : X, R+3 < ‖x‖ → C.χ i x = c := by
  cases i with
  | none => exact ⟨1,fun x hx => C.one none x (show R+r/4 < ‖x‖ by linarith [L.r_mem.2])⟩
  | some j =>
    refine ⟨0,fun x hx => ?_⟩
    by_contra hn
    have hh : ‖x‖ < 2*r := C.support (some j) (subset_tsupport _ hn)
    linarith [L.R_ge,L.r_mem.2]

end Cutoffs

variable [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y]

structure Input {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] (L : Layout Y r R N) (A : Type*) (Λ M : ℝ) (B : ℕ → ℝ)
    extends Seed L Λ where
  size : 0 ≤ M
  higher : ∀ j, 0 ≤ B j
  g : A → BilinearField S Y
  k : A → BilinearField S Y
  metric : ∀ α, IsRiemannian S (g α)
  complete : ∀ α, (metric α).LengthComplete
  regular : ∀ α, Curvature.Atlas.SmoothEntries Initial.basis (k α)
  symmetric : ∀ α p v w, k α p v w = k α p w v
  constraints : ∀ α, Initial.Constraints (metric α) (k α)
  controlled : ∀ α, L.Controlled (g α) Λ
  mixed : ∀ α, L.MixedBound (g α) (k α) M
  core_orders : ∀ α i j, higherSize (Weighted.ball (2*r)) (L.φ i) (g α) (k α) j ≤
    ENNReal.ofReal (B j)
  end_orders : ∀ α j, higherSize (exterior R) L.Φ (g α) (k α) j ≤ ENNReal.ofReal (B j)

namespace Input

variable (P : Input L A Λ M B)

def datum (α : A) : MaximalData where
  M := Y
  g := P.g α
  metric := P.metric α
  complete := P.complete α
  k := P.k α
  regular := P.regular α
  symmetric := P.symmetric α
  constraints := P.constraints α

theorem metric_smooth (α : A) : Curvature.Atlas.SmoothEntries Initial.basis (P.g α) :=
  Layout.metric_entries (P.datum α)

theorem orders (α : A) (i : L.Patches) (j : ℕ) :
    higherSize (Domains.D r R i) (L.θ i) (P.g α) (P.k α) j ≤ ENNReal.ofReal (B j) := by
  cases i with
  | none => exact P.end_orders α j
  | some l => exact P.core_orders α l j

end Input
end Curvature.WaveAtlas
