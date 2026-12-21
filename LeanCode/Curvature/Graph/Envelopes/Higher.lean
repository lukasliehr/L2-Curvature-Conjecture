import Curvature.Graph.Envelopes.Slices
import Curvature.Graph.Ambient

/-!
# Weighted bounds starting at order two

Truncate the list of high Sobolev caps at exactly the finite order
supplied to the ambient estimate. On the bounded core charts the
pointwise jet estimate and finite ball volume suffice.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Envelopes

open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (maximum maximum_nonneg maximum_continuous)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Labels (larger extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {β : ℝ} {j : ℕ}

def n (β : ℝ) (j : ℕ) := ⌊((j-2+3:ℕ):ℝ)/(1-β)⌋₊+1

theorem n_lower (β : ℝ) (j : ℕ) : ((j-2+3:ℕ):ℝ)/(1-β) < n β j := by
  simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (((j-2+3:ℕ):ℝ)/(1-β))

def sliceCaps (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j i : ℕ) :=
  if 2 ≤ i ∧ i ≤ 2+n β j then sliceCost Z B i else 0

def endCost (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j : ℕ) :=
  ENNReal.ofReal (Ambient.cost Z.c.a j β (n β j) Z.c.S (sliceCaps Z B β j))

def ballCost (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :=
  (1 + volume (ball (0:X) (5*r/4)) ^ (1/2 : ℝ)) * ENNReal.ofReal (Z.c.jet B j)

def upper (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j : ℕ) :=
  ballCost Z B j + endCost Z B β j

theorem ballCost_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) : ballCost Z B j < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne⟩) ENNReal.ofReal_lt_top

theorem upper_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j : ℕ) : upper Z B β j < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ballCost_finite Z B j,ENNReal.ofReal_lt_top⟩

def depth (β : ℝ) (j : ℕ) := max (j+1) (3+n β j)

theorem upper_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ} (β : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (he : ∀ k, 3 ≤ k → k ≤ depth β j → B k = B' k) : upper Z B β j = upper Z B' β j := by
  have hh : sliceCaps Z B β j = sliceCaps Z B' β j := by
    funext i
    rw [sliceCaps,sliceCaps]
    split
    · rename_i h
      exact sliceCost_congr Z B B' i (fun k hk hk' => he k hk (by unfold depth; omega))
    · rfl
  rw [upper,upper,endCost,endCost,hh,ballCost,ballCost,
    Z.c.jet_congr hj (B := B) (B' := B') (fun k hk hk' => he k hk (by unfold depth; omega))]

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {A : Type*} {P : Input L A Λ M B} (O : Output Z P) (α : A)

theorem ball_control (b : ↥Z.selection.chosen) (β : ℝ) (hj : 1 ≤ j) :
    let U := larger Z.selection (some b)
    let f := maximum O α (some b) j
    eLpNorm (U.weighted β f) 2 U.μ ≤ ballCost Z B j ∧
      ∀ᵐ x ∂U.μ, ‖U.weighted β f x‖ₑ ≤ ballCost Z B j := by
  intro U f
  have hw : U.weighted β f = f := by
    funext x
    change (1:ℝ) ^ β • f x = f x
    rw [Real.one_rpow,one_smul]
  have hb (x : X) : ‖f x‖ ≤ Z.c.jet B j := by
    rw [Real.norm_of_nonneg (maximum_nonneg O α (some b) j x)]
    exact Strip.maximum_le O α (some b) hj x
  rw [hw,ballCost,add_mul,one_mul]
  constructor
  · have hh := Background.l2_of_bound (μ := U.μ) (.of_forall hb)
    rw [Spaces.Patch.μ,Measure.restrict_apply_univ] at hh
    exact hh.trans le_add_self
  · exact .of_forall fun x => (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x) :
      ‖f x‖ₑ ≤ ENNReal.ofReal (Z.c.jet B j)).trans le_self_add

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem end_control (hβ : β ∈ Ico (0:ℝ) 1) (hj : 2 ≤ j) :
    let U := larger Z.selection none
    let f := maximum O α none j
    eLpNorm (U.weighted β f) 2 U.μ ≤ endCost Z B β j ∧
      ∀ᵐ x ∂U.μ, ‖U.weighted β f x‖ₑ ≤ endCost Z B β j := by
  intro U f
  have hN (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 2+n β j) :
      0 ≤ sliceCaps Z B β j i := by
    rw [sliceCaps,if_pos ⟨hi,hi'⟩]
    exact sliceCost_nonneg _ _ _
  have hs (t) (ht : t ∈ Icc (-(Z.c.a/2)) (Z.c.a/2)) :
      eLpNorm (fun x => Weighted.weight x • Ambient.jet 2 (packed O α) (point t x)) 2 volume ≤
        ENNReal.ofReal Z.c.S := by
    have hh := half_time (Z := Z) ht
    simp_rw [packed,ambient_jet (end_smooth O α) _ (wave_time hh)]
    exact le_self_add.trans (packet_weighted O α hh)
  have hh (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 2+n β j)
      (t) (ht : t ∈ Icc (-(Z.c.a/2)) (Z.c.a/2)) :
      eLpNorm (fun x => Ambient.jet i (packed O α) (point t x)) 2 volume ≤
        ENNReal.ofReal (sliceCaps Z B β j i) := by
    have hh := half_time (Z := Z) ht
    rw [sliceCaps,if_pos ⟨hi,hi'⟩]
    simp_rw [packed,ambient_jet (end_smooth O α) _ (wave_time hh)]
    exact packet_slice O α (by omega) hh
  obtain ⟨_,hb,h₂⟩ := Ambient.envelope (a := Z.c.a) (Q := packed O α)
    (Y := Strip.spatial O α none) (D := (U.D : Set X)) (n := n β j)
    (T := Strip.width Z) (S := Z.c.S) (N := sliceCaps Z B β j)
    Z.c.a_pos hj hβ (n_lower β j) (zero_le_one.trans Z.c.S_ge) hN (packed_smooth O α)
    hs hh U.D.isOpen ⟨Strip.positive Z,(Strip.bounds Z).1⟩
    ((Z.D.Ymap_smooth O.W.Q α none).continuousOn.mono fun _ h => ⟨Strip.time_flow Z h.1,trivial⟩)
    (fun t ht x _ => by
      obtain ⟨h₁,h₂⟩ := Strip.displacement O α none ht x
      exact h₁.trans (h₂.trans (by linarith [L.r_mem.2])))
  have he : f = Ambient.maximum j (packed O α) (Strip.spatial O α none) (Strip.width Z) :=
    funext (maximum_eq O α j)
  constructor
  · rw [he]
    exact h₂
  · filter_upwards [ae_restrict_mem U.D.isOpen.measurableSet] with x hx
    have hn : 0 ≤ f x := maximum_nonneg O α none j x
    change ‖Weighted.weight x ^ β * f x‖ₑ ≤ _
    rw [Real.enorm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Weighted.weight_pos x).le _) hn),he]
    exact ENNReal.ofReal_le_ofReal (hb x hx)

theorem upper_bound (i : Strip.Index Z) (hβ : β ∈ Ico (0:ℝ) 1) (hj : 2 ≤ j) :
    let U := larger Z.selection i
    let f := maximum O α i j
    eLpNorm (U.weighted β f) 2 U.μ ≤ upper Z B β j ∧
      Control U β f (upper Z B β j) := by
  have hb :
      let U := larger Z.selection i
      let f := maximum O α i j
      eLpNorm (U.weighted β f) 2 U.μ ≤ upper Z B β j ∧
        ∀ᵐ x ∂U.μ, ‖U.weighted β f x‖ₑ ≤ upper Z B β j := by
    cases i with
    | none =>
      obtain ⟨h₂,htop⟩ := end_control O α hβ hj
      exact ⟨h₂.trans le_add_self,htop.mono fun _ hx => hx.trans le_add_self⟩
    | some b =>
      obtain ⟨h₂,htop⟩ := ball_control O α b β (show 1 ≤ j by omega)
      exact ⟨h₂.trans le_self_add,htop.mono fun _ hx => hx.trans le_self_add⟩
  exact ⟨hb.1,Control.of_weighted (upper_finite ..) (fun x _ => Labels.weight_one _ _ x)
    hβ.1 hb.1 hb.2⟩

end Curvature.Graph.Envelopes
