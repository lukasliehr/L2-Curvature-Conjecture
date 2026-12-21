import Curvature.Graph.Coefficients.Time
import Curvature.Graph.Coefficients.Directions

/-!
# Uniform coefficients for the weak graph formula

In Lemma 28.22 the leading term has uniformly bounded derivatives.
For the lower term a time derivative removes the possibility of a
single first derivative of the ambient metric. The statements below
bound all joint derivatives, including time and slope arguments.
-/

open Filter Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Coefficients
open scoped Curvature.Graph.SpatialFlow Curvature.Graph.SmoothMap
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
open Einstein (Sym)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (Jet)
local notation "I" => 𝓘(ℝ,X)

universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {m : ℕ}

namespace Sample

open CoefficientFormula (leading lower)

theorem simultaneous (Z : Plan L Λ M) (B : ℕ → ℝ) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : Sample.{u,v} Z B m, ∀ n ≤ m,
      ‖iteratedFDeriv ℝ n s.principal s.base‖ ≤ C ∧
      ‖iteratedFDeriv ℝ n s.remainder s.base‖ ≤ C * s.D ∧
      (n+1 ≤ m → ‖iteratedFDeriv ℝ n
        (fun z => fderiv ℝ s.remainder z rate) s.base‖ ≤ C * s.H) := by
  obtain ⟨C,hC,ha⟩ := (principal_control (Z := Z) (B := B) (m := m)).uniform
  obtain ⟨D,hD,hb⟩ := (remainder_control (Z := Z) (B := B) (m := m)).uniform
  have he : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : Sample.{u,v} Z B m, ∀ n, n+1 ≤ m →
      ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ s.remainder z rate) s.base‖ ≤ K * s.H := by
    rcases Nat.eq_zero_or_pos m with hz|hp
    · exact ⟨1,le_rfl,fun _ n hn => by omega⟩
    obtain ⟨K,hK,he⟩ := (lower_time (Z := Z) (B := B) hp).uniform
    exact ⟨K,hK,fun s n hn => he s n (by omega)⟩
  obtain ⟨K,hK,hk⟩ := he
  refine ⟨max C (max D K),hC.trans (le_max_left _ _),fun s n hn => ?_⟩
  exact ⟨(ha s n hn).trans ((mul_one _).le.trans (le_max_left _ _)),
    (hb s n hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) s.D_nonneg),
    fun hj => (hk s n hj).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) s.H_nonneg)⟩

end Sample

def caps (B : ℕ → ℝ) (m j : ℕ) : ℝ := if 3 ≤ j ∧ j ≤ max 3 (m+2) then B j else 0

def cost (Z : Plan L Λ M) (B : ℕ → ℝ) (m : ℕ) :=
  (Sample.simultaneous.{u,v} Z (caps B m) m).choose

theorem cost_one (Z : Plan L Λ M) (B : ℕ → ℝ) (m : ℕ) : 1 ≤ cost.{u,v} Z B m :=
  (Sample.simultaneous.{u,v} Z (caps B m) m).choose_spec.1

theorem cost_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ} (m : ℕ)
    (he : ∀ j, 3 ≤ j → j ≤ max 3 (m+2) → B j = B' j) :
    cost.{u,v} Z B m = cost.{u,v} Z B' m := by
  have hh : caps B m = caps B' m := by
    funext j
    unfold caps
    split_ifs with hj
    · exact he j hj.1 hj.2
    · rfl
  exact congrArg (fun b => (Sample.simultaneous.{u,v} Z b m).choose) hh

open CoefficientFormula (leading lower)

theorem estimate {A : Type u} {P : Input L A Λ M B} (O : Output Z P)
    (α : A) (i : Strip.Index Z) {x : X} {z : Point} (hx : x ∈ Labels.extended Z.selection i)
    (ht : z.1 ∈ Strip.times Z) (hp : ‖z.2‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    {n : ℕ} (hn : n ≤ m) :
    ‖iteratedFDeriv ℝ n (leading O α i x) z‖ ≤ cost.{u,v} Z B m ∧
    ‖iteratedFDeriv ℝ n (lower O α i x) z‖ ≤ cost.{u,v} Z B m *
      (Envelopes.H O α i m x + Strip.maximum O α i 1 x) ∧
    (n+1 ≤ m → ‖iteratedFDeriv ℝ n
      (fun p => fderiv ℝ (lower O α i x) p (1,0)) z‖ ≤
        cost.{u,v} Z B m * Envelopes.H O α i m x) := by
  let s : Sample.{u,v} Z (caps B m) m :=
    ⟨A,B,fun j h₁ h₂ => (if_pos ⟨h₁,h₂⟩).symm,P,O,α,i,x,hx,z,ht,hp⟩
  exact (Sample.simultaneous.{u,v} Z (caps B m) m).choose_spec.2 s n hn

end Curvature.Graph.Coefficients
