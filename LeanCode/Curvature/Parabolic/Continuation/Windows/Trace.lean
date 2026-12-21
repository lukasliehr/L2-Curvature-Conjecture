import Curvature.Parabolic.Continuation.Windows.Bounds
import Curvature.Parabolic.Graph.Reduction.Basic

/-!
# Admissible trace data on the smaller parameter neighbourhood

For `st:fd023-1:restart-windows` each trace uses the given solution.
Only the open neighbourhood changes. The bound at the centre, the
data bound, the radius and hence the duration stay fixed.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Graph (Plane)
open Graph.Reduction (Family time time_pos initialSlope orderSix)
open Sobolev (Domain Hs axis)
local notation "rep" => Hs.realRepresentative
set_option maxHeartbeats 450000

variable {d : ℕ} (p : Parameters d) {c : ℝ} {U : Set (Domain d)}

open scoped Classical in
def trace (c : ℝ) (j : ℕ) (z : Domain d) : H (j:ℝ) :=
  if hz : z ∈ p.Λ then p.order j ⟨z,hz⟩ c else 0

theorem trace_eq (c : ℝ) (j : ℕ) {z : Domain d} (hz : z ∈ p.Λ) :
    trace p c j z = p.order j ⟨z,hz⟩ c := dif_pos hz

def Smooth (c : ℝ) (U : Set (Domain d)) : Prop :=
  ∀ j, ContDiffOn ℝ ∞ (trace p c j) U

theorem smooth_start (hs : U ⊆ p.Λ) : Smooth p p.a U := by
  intro j
  refine (contDiffOn_const (c := (0 : H (j:ℝ)))).congr ?_
  intro z hz
  rw [trace_eq p _ _ (hs hz),p.initial_class]

theorem trace_value (hc : c ∈ p.interval) {z : Domain d} (hz : z ∈ p.Λ) :
    rep (trace p c 6 z) = fun y => p.r ⟨z,hz⟩ (c,y) := by
  rw [trace_eq p _ _ hz]
  exact ((p.solution z hz).extension.path.remainder_eq (by decide : 2 ≤ 6)
    ((p.solution z hz).inside hc)).symm

theorem trace_slope (hc : c ∈ p.interval) {z : Domain d} (hz : z ∈ p.Λ) (y : Plane) :
    initialSlope (orderSix (trace p c 6 z)) y = Graph.slope (p.f ⟨z,hz⟩) (c,y) := by
  let v := orderSix (trace p c 6 z)
  have he : (fun x => p.f ⟨z,hz⟩ (c,x)) = fun x => c + rep v x := by
    funext x
    rw [p.height]
    unfold v orderSix
    rw [realLower_value (by norm_num),trace_value p hc hz]
  have hv : ContDiff ℝ 1 (rep v) :=
    Hs.realRepresentative_contDiff (k := 1) (by norm_num) v
  apply PiLp.ext
  intro i
  change fderiv ℝ (rep v) y (axis i) = lineDeriv ℝ (fun x => p.f ⟨z,hz⟩ (c,x)) y (axis i)
  rw [he]
  exact ((((hv.differentiable one_ne_zero y).hasFDerivAt.const_add c).hasLineDerivAt
    (axis i)).lineDeriv).symm

theorem trace_common (hc : c ∈ p.interval) (j : ℕ) {z : Domain d} (hz : z ∈ p.Λ) :
    realLower (Nat.cast_nonneg j) 2 ℝ (trace p c j z) =
      realLower (by norm_num : (0:ℝ) ≤ ((0:ℕ):ℝ)) 2 ℝ (trace p c 0 z) := by
  rw [trace_eq p _ _ hz,trace_eq p _ _ hz]
  have he : realLower (show ((0:ℕ):ℝ) ≤ j by simp) 2 ℝ (p.order j ⟨z,hz⟩ c) =
      p.order 0 ⟨z,hz⟩ c := (p.solution z hz).extension.path.common j c ((p.solution z hz).inside hc)
  rw [← he,realLower_trans]

theorem shrink (l : p.Λ) (hc : c ∈ p.interval) (ho : IsOpen U) (hl : l.val ∈ U)
    (hu : Smooth p c U) :
    ∃ V, IsOpen V ∧ l.val ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, ‖trace p c 6 z‖ ≤ budget p l := by
  refine ⟨U ∩ (fun z => ‖trace p c 6 z‖) ⁻¹' Iio (budget p l),
    (hu 6).continuousOn.norm.isOpen_inter_preimage ho isOpen_Iio,
    ⟨hl,?_⟩,inter_subset_left,fun _ hz => le_of_lt hz.2⟩
  change ‖trace p c 6 l.val‖ < _
  rw [trace_eq p _ _ l.property]
  exact margin p l hc

structure Setup (l : p.Λ) where
  neighbourhood : Set (Domain d)
  isOpen : IsOpen neighbourhood
  centre : l.val ∈ neighbourhood
  subset : neighbourhood ⊆ p.Λ
  M : ℝ
  nonneg : 0 ≤ M
  bound : ∀ z ∈ neighbourhood, Graph.size 6 (p.g z) (p.k z) ≤ M

theorem setup (l : p.Λ) : Nonempty (Setup p l) := by
  obtain ⟨U,ho,hl,hs,M,hM,hb⟩ := local_bound p l
  exact ⟨U,ho,hl,hs,M,hM,hb⟩

namespace Setup
variable {p} {l : p.Λ} (A : Setup p l)

def T := time (budget p l) p.R A.M

theorem pos : 0 < A.T := time_pos _ _ _

def data (hc : c ∈ p.interval) (ho : IsOpen U) (hs : U ⊆ A.neighbourhood)
    (hu : Smooth p c U) (hb : ∀ z ∈ U, ‖trace p c 6 z‖ ≤ budget p l) : Family d where
  Λ := U
  isOpen := ho
  c := c
  K := budget p l
  r := p.R
  M := A.M
  K_nonneg := (budget_pos p l).le
  r_pos := (p.data l l.property).pos
  M_nonneg := A.nonneg
  g := p.g
  k := p.k
  joint_smooth := p.smooth.mono (prod_mono (hs.trans A.subset) Subset.rfl)
  data z hz := (p.data z (A.subset (hs hz))).toData
  small z hz := p.small z (A.subset (hs hz))
  size_le z hz := A.bound z (hs hz)
  v := trace p c
  smooth := hu
  common j z hz := trace_common p hc j (A.subset (hs hz))
  norm_le := hb
  slope_le z hz y := by
    rw [trace_slope p hc (A.subset (hs hz))]
    exact p.slope_bound _ _ ⟨hc,mem_univ _⟩

end Setup
end Curvature.Parabolic.Continuation.Windows
