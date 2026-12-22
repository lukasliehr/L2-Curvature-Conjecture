import Curvature.Optical.Massive.Commutator.Tests

/-!
# The time commutator on compact tests

Testing uses Lebesgue product volume on the open slab. The proof
first works on linear test actions, hence in particular on all
locally integrable inputs, without assumptions on their derivatives.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Distributions
noncomputable section

namespace Curvature.Optical.Massive.Commutator.Weak

open Sharp (X openSlab)
open CutTrace (Base Pair entry first second coefficient rotation)
open SectionCurl.Commutator (strip D Z D_smooth)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M)
    {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "dt" => SectionCurl.Commutator.T
local notation "U" => ClosedData.cylinder 0 s X

theorem scalar_add {m : Base → ℝ} (hm : ContDiffOn ℝ ∞ m U) (F G : Action s W) :
    scalar hm (F+G) = scalar hm F + scalar hm G := rfl

theorem frame_rate (i j : Pair) (F : Action s W) :
    scalar (D_smooth («J» := J) dt (CutTrace.entry_smooth H i j)) F =
      -(∑ k, scalar (K_smooth H i k) (scalar (CutTrace.entry_smooth H k j) F)) := by
  apply LinearMap.ext
  intro φ
  simp only [Fin.sum_univ_two,LinearMap.neg_apply,LinearMap.add_apply,scalar_apply,
    ← map_add, ← map_neg]
  apply congrArg F
  refine test_ext fun x hx => ?_
  simp only [FunLike.coe_add,FunLike.coe_neg,Pi.add_apply,Pi.neg_apply]
  rw [mulTest_apply _ _ hx, mulTest_apply _ _ hx, mulTest_apply _ _ hx,
    mulTest_apply _ _ hx, mulTest_apply _ _ hx, frame_D H (subset hx)]
  simp only [Fin.sum_univ_two]
  ring

theorem connection_rate (i : Pair) (F : Action s W) :
    scalar (D_smooth («J» := J) dt (connection_smooth H i)) F =
      -(∑ k, scalar (K_smooth H i k) (scalar (connection_smooth H k) F)) +
      scalar (twist_smooth H i) F := by
  apply LinearMap.ext
  intro φ
  simp only [Fin.sum_univ_two,LinearMap.neg_apply,LinearMap.add_apply,scalar_apply,
    ← map_add, ← map_neg]
  apply congrArg F
  refine test_ext fun x hx => ?_
  simp only [FunLike.coe_add,FunLike.coe_neg,Pi.add_apply,Pi.neg_apply]
  rw [mulTest_apply _ _ hx, mulTest_apply _ _ hx, mulTest_apply _ _ hx,
    mulTest_apply _ _ hx, mulTest_apply _ _ hx, mulTest_apply _ _ hx, connection_D H (subset hx)]
  simp only [Fin.sum_univ_two]
  ring

def row (S : W →L[ℝ] W) (i : Pair) (F : Action s W) : Action s W :=
  (∑ j, scalar (CutTrace.entry_smooth H i j) (derivative (Z (Sobolev.axis j)) F)) +
    scalar (connection_smooth H i) (post S F)

def grad (S : W →L[ℝ] W) (F : Action s W) : Action s (Sobolev.Gradient 2 W) where
  toFun φ := WithLp.toLp 2 fun i => row H S i F φ
  map_add' φ ψ := PiLp.ext fun i => map_add (row H S i F) φ ψ
  map_smul' c φ := PiLp.ext fun i => map_smul (row H S i F) c φ

theorem grad_apply (S : W →L[ℝ] W) (F : Action s W) (φ : Test s) (i : Pair) :
    grad H S F φ i = row H S i F φ := rfl

set_option maxHeartbeats 450000 in
theorem commutator (S : W →L[ℝ] W) (i : Pair) (F : Action s W) :
    derivative dt (row H S i F) - row H S i (derivative dt F) =
      -(∑ k, scalar (K_smooth H i k) (row H S k F)) +
         scalar (twist_smooth H i) (post S F) := by
  unfold row
  simp only [Fin.sum_univ_two,derivative_add,scalar_add]
  rw [leibniz H.d.lt (CutTrace.entry_smooth H i 0),
    leibniz H.d.lt (CutTrace.entry_smooth H i 1),
    leibniz H.d.lt (connection_smooth H i), derivative_post,
    mixed dt (Z (Sobolev.axis 0)), mixed dt (Z (Sobolev.axis 1)),
    frame_rate H i 0, frame_rate H i 1, connection_rate H i]
  simp only [Fin.sum_univ_two]
  abel

theorem distribution (S : W →L[ℝ] W) (i : Pair) {F : Base → W}
    (hF : LocallyIntegrableOn F (openSlab s) volume) :
    derivative dt (row H S i (ordinary hF)) - row H S i (derivative dt (ordinary hF)) =
      -(∑ k, scalar (K_smooth H i k) (row H S k (ordinary hF))) +
        scalar (twist_smooth H i) (post S (ordinary hF)) :=
  commutator H S i _

theorem contract (S : W →L[ℝ] W) (A : Sobolev.Gradient 2 W →L[ℝ] V) (F : Action s W) :
    derivative dt (post A (grad H S F)) - post A (grad H S (derivative dt F)) =
      post A (derivative dt (grad H S F) - grad H S (derivative dt F)) := by
  rw [derivative_post]
  apply LinearMap.ext
  intro φ
  exact (map_sub A _ _).symm

end Curvature.Optical.Massive.Commutator.Weak
