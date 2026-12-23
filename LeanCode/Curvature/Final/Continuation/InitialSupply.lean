import Curvature.Harmonic.Exterior.Data
import Curvature.Restart.Assemble
import Curvature.Terminal.Carrier
import Curvature.Terminal.Entry.InitialAtlas
import Curvature.Terminal.RestartFamily.Uniform

/-!
# The first closed development of an asymptotically flat datum

First step of `st:main:continuation`. The harmonic chart of a one-ended datum with finite sizes of
every order, restricted to the exterior of radius `s₀+1`, gives a fixed atlas with bounds of every
order. The common forward development of this singleton family exists on a closed interval. The
end of the fixed atlas is kept as input of the later restarts. A closed development has a copy
with the same labels in each spacetime universe.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Final.Continuation

open ClassicalLapse (EndData)
open Harmonic (X metricMatrix)
open Propagation (CutDevelopment)
open Restart.NormalBounds.Dilation (entriesIso)
open Sobolev (classicalGradient)
open Terminal.InitialEnd (gradient_isometry unweighted_restrict weighted_restrict)
open Terminal.RestartFamily (array_matrix deviation_matrix)
open Weighted (MemSobolev MemWeighted Region exterior)

universe u v z

/-! ### Memberships under a change of the array type -/

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F)
    {Ω V : Region} {s : ℕ} {δ : ℝ} {f : X → E}

theorem weighted_isometry (hf : MemWeighted Ω s δ f) (hV : V ≤ Ω) : MemWeighted V s δ (e ∘ f) :=
  ⟨(hf.1.restrict hV).linear e.toContinuousLinearEquiv.toContinuousLinearMap,
    (weighted_restrict e hf.1 hV).trans_lt hf.2⟩

theorem sobolev_isometry (hf : MemSobolev Ω s f) (hV : V ≤ Ω) : MemSobolev V s (e ∘ f) :=
  ⟨(hf.1.restrict hV).linear e.toContinuousLinearEquiv.toContinuousLinearMap,
    (unweighted_restrict e hf.1 hV).1.trans_lt hf.2⟩

end Isometry

/-! ### The end and the first development -/

variable {D : MaximalData.{u}}

/-- The end of a controlled input and its first development belong to the datum itself. -/
theorem input_supply {Y : Type u} [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold 𝓘(ℝ,X) ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] {r R Λ M : ℝ}
    {N : ℕ} {L : WaveAtlas.Layout Y r R N} {B : ℕ → ℝ} (P : WaveAtlas.Input L PUnit.{1} Λ M B)
    (hP : P.datum ⟨⟩ = D) :
    ∃ H : EndData D, MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g) ∧
      MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k) ∧
      ∃ (b : ℝ) (A : ℕ → ℝ), 0 < b ∧ (∀ q, 0 < A q) ∧ Restart.Realized D b A := by
  subst hP
  obtain ⟨a,A,h⟩ := Restart.common_on_atlas L P.toSeed P.size
  obtain ⟨ha,hA,-,hr⟩ := h B P.higher
  obtain ⟨h₁,h₂⟩ := Restart.original_weighted P ⟨⟩
  exact ⟨Restart.originalEnd P ⟨⟩,h₁,h₂,a B/2,A B,half_pos ha,hA,hr P ⟨⟩⟩

/-- **The first closed development.** A one-ended datum with finite sizes of every order has an end
with both weighted memberships and all ordinary orders, and a smooth admissible development on
some interval `[0,b]`, `b > 0`, with bounds of every order on all leaves. -/
theorem initial_supply (h : D.AsymptoticallyFlat) (hP : ∀ j, D.P j < ⊤) :
    ∃ H : EndData D, MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g) ∧
      MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k) ∧
      ∃ (b : ℝ) (A : ℕ → ℝ), 0 < b ∧ (∀ q, 0 < A q) ∧ Restart.Realized D b A := by
  obtain ⟨s₀,c,hs₀,hK,hc,hg,hk,hq⟩ := D.harmonic_data h
  have hle : exterior (s₀+1) ≤ exterior s₀ := Weighted.exterior_anti (by linarith)
  obtain ⟨hn,N,L,Λ,M,B,P,-,-,hD⟩ := Terminal.Entry.initial_input (D := D) (x := c.y) (s₀ := s₀)
    (l := 25/8) hK hs₀.le c.chart (compl_compl _).symm c.target (by norm_num)
    (fun y hy v => ⟨(by norm_num : (25/8:ℝ)⁻¹*‖v‖^2 = 8/25*‖v‖^2).trans_le (hc y hy v).1,
      (hc y hy v).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩)
    (by
      rw [deviation_matrix]
      exact weighted_isometry entriesIso.symm hg hle)
    (by
      rw [array_matrix]
      exact weighted_isometry entriesIso.symm hk hle)
    (fun q => by
      obtain ⟨h₁,h₂⟩ := hq (s₀+1) (lt_add_one s₀) q fun _ => hP _
      rw [WaveAtlas.derivative,array_matrix,array_matrix,gradient_isometry]
      exact ⟨sobolev_isometry (LinearIsometryEquiv.piLpCongrRight 2
        (fun _ : Fin 3 => entriesIso.symm)) h₁ le_rfl,sobolev_isometry entriesIso.symm h₂ le_rfl⟩)
    PUnit.{1}
  letI := hn
  exact input_supply P (hD ⟨⟩)

/-! ### The spacetime universe -/

/-- A closed development has a copy with the same labels in each spacetime universe. -/
theorem closed_copy {b : ℝ} (P : CutDevelopment.{u,v} D b) :
    Nonempty (CutDevelopment.{u,z} D b) := by
  obtain ⟨N,_,_,_,_,_,Φ,g',t',_,_,d',hd,-,-,ha,-⟩ := Terminal.Carrier.copy.{z} P.dev P.clock
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  exact ⟨{ Y := N
           J := P.J
           carrier := P.carrier
           t := t'
           g := g'
           ι := Φ ∘ P.ι
           F := Φ ∘ P.F
           dev := d'
           clock := hd
           admissible := ha P.admissible }⟩

end Curvature.Final.Continuation
