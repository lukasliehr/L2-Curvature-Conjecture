import Curvature.Graph.SpatialFlow.Norms

/-!
# The full wave jet bounds the operator derivatives

For Lemma 28.22 all ordered slots are retained in the envelope.
Coordinate expansion in the full four-dimensional frame gives
an operator bound at every order, including degree zero.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open Sobolev (axis directional)
open WaveAtlas.JetBounds (entries norm_entries)

theorem operator_bound {G : Einstein.X → Einstein.Sym 4} {Ω : Set Einstein.X}
    (ho : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (j : ℕ) {t : ℝ} {x : X}
    (hp : point t x ∈ Ω) :
    ‖iteratedFDeriv ℝ j G (point t x)‖ ≤ 4^j * ‖entries j G (point t x)‖ := by
  let T := iteratedFDeriv ℝ j G (point t x)
  have he (σ : Fin j → Fin 4) :
      ‖T (axis ∘ σ)‖ ≤ ‖entries j G (point t x)‖ := by
    rw [norm_entries ho hG j hp]
    have hs := Sobolev.directional_eq_iteratedFDeriv ho
      (hG.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) le_rfl (axis ∘ σ) hp
    rw [← List.map_ofFn] at hs
    change directional ((List.ofFn σ).map axis) G (point t x) = T (axis ∘ σ) at hs
    rw [← hs]
    exact (Einstein.op_le_entryNorm _).trans
      (PiLp.norm_apply_le (Einstein.Filled.Ordered.array j G t x) σ)
  refine (Sobolev.opNorm_le_sum_coords T).trans
    ((Finset.sum_le_sum (fun σ _ => he σ)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rfl

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R₀ Λ M : ℝ} {N : ℕ} {L : Layout Y r R₀ N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {t : ℝ}

local notation "J" => Ioo (-Z.c.T) Z.c.T
local notation "D" => Einstein.NormalFlow.box Z.c.T univ

theorem metric_bound (j : ℕ) (ht : t ∈ Strip.times Z) (x : X) :
    ‖iteratedFDeriv ℝ j (Strip.matrix O α i) (Strip.path O α i (t,x))‖ ≤
      4^j * Strip.maximum O α i j x :=
  (operator_bound (Einstein.Iteration.isOpen_openSlab _)
    (Z.D.metric_smooth O.W.Q α (Strip.key Z i)) j
    (t := t) (x := Strip.spatial O α i (t,x)) (Strip.path_mem O α i ht x)).trans
      (mul_le_mul_of_nonneg_left (Strip.le_maximum O α i j x ht) (by positivity))

theorem first_bound (ht : t ∈ Strip.times Z) (x : X) :
    ‖fderiv ℝ (Strip.matrix O α i) (Strip.path O α i (t,x))‖ ≤
      4 * Strip.maximum O α i 1 x := by
  simpa only [norm_iteratedFDeriv_one,pow_one] using metric_bound O α i 1 ht x

theorem second_bound (ht : t ∈ Strip.times Z) (x : X) :
    ‖fderiv ℝ (fderiv ℝ (Strip.matrix O α i)) (Strip.path O α i (t,x))‖ ≤
      4^2 * Strip.maximum O α i 2 x := by
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact metric_bound O α i 2 ht x

end Curvature.Graph.SpatialFlow
