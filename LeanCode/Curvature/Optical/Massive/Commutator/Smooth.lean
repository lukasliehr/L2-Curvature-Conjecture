import Curvature.Optical.Massive.Commutator.Geometry

/-!
# The time commutator on smooth parallel components

The same formula applies to any constant infinitesimal rotation S
on a component space. All derivatives are taken within the original
interval, including the two endpoints.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Commutator

open Sharp (X)
open CutTrace (Base Pair entry first second coefficient rotation)
open SectionCurl.Commutator (strip D Z D_time D_smooth D_add mixed)

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "dt" => SectionCurl.Commutator.T

theorem D_mul {J : Time.Domain} {m : Base → ℝ} {F : Base → W} {z : Base}
    (hm : ContDiffOn ℝ ∞ m (strip J)) (hF : ContDiffOn ℝ ∞ F (strip J)) (hz : z ∈ strip J) :
    D J dt (fun y => m y • F y) z = D J dt m z • F z + m z • D J dt F z := by
  have h := (D_time hm hz).smul (D_time hF hz)
  have he := (D_time (hm.smul hF) hz).derivWithin (J.uniqueDiff _ hz.1)
  rw [add_comm]
  exact he.symm.trans (h.derivWithin (J.uniqueDiff _ hz.1))

theorem D_post {J : Time.Domain} (A : W →L[ℝ] V) {F : Base → W} {z : Base}
    (hF : ContDiffOn ℝ ∞ F (strip J)) (hz : z ∈ strip J) :
    D J dt (fun y => A (F y)) z = A (D J dt F z) := by
  have h := A.hasFDerivAt.comp_hasDerivWithinAt z.1 (D_time hF hz)
  have he := (D_time (A.contDiff.comp_contDiffOn hF) hz).derivWithin (J.uniqueDiff _ hz.1)
  exact he.symm.trans (h.derivWithin (J.uniqueDiff _ hz.1))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M) {z : Base} (S : W →L[ℝ] W)
    {F : Base → W}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "U" => ClosedData.cylinder 0 s X

def row (S : W →L[ℝ] W) (i : Pair) (F : Base → W) (z : Base) :=
  (∑ j, entry H i j z • D J (Z (Sobolev.axis j)) F z) + connection H i z • S (F z)

def grad (S : W →L[ℝ] W) (F : Base → W) (z : Base) : Sobolev.Gradient 2 W :=
  WithLp.toLp 2 fun i => row H S i F z

theorem row_smooth (hF : ContDiffOn ℝ ∞ F U) (i : Pair) :
    ContDiffOn ℝ ∞ (row H S i F) U :=
  (ContDiffOn.sum fun j _ => (CutTrace.entry_smooth H i j).smul
    (D_smooth («J» := J) (Z (Sobolev.axis j)) hF)).add
      ((connection_smooth H i).smul (S.contDiff.comp_contDiffOn hF))

theorem grad_smooth (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (grad H S F) U :=
  (contDiffOn_piLp 2).mpr fun i => row_smooth H S hF i

set_option maxHeartbeats 450000 in
theorem smooth (hF : ContDiffOn ℝ ∞ F U) (hz : z ∈ U) (i : Pair) :
    D J dt (row H S i F) z - row H S i (D J dt F) z =
      -(∑ k, K H i k z • row H S k F z) + twist H i z • S (F z) := by
  have hd (j) := D_smooth («J» := J) (Z (Sobolev.axis j)) hF
  have he (j) := (CutTrace.entry_smooth H i j).smul (hd j)
  have hs := S.contDiff.comp_contDiffOn hF (n := ∞)
  have hc := (connection_smooth H i).smul hs
  unfold row
  simp only [Fin.sum_univ_two]
  erw [D_add («J» := J) dt hz ((he 0).add (he 1)) hc,
    D_add («J» := J) dt hz (he 0) (he 1),
    D_mul («J» := J) (CutTrace.entry_smooth H i 0) (hd 0) hz,
    D_mul («J» := J) (CutTrace.entry_smooth H i 1) (hd 1) hz,
    D_mul («J» := J) (connection_smooth H i) hs hz,
    D_post («J» := J) S hF hz, frame_D H hz, frame_D H hz, connection_D H hz]
  simp only [mixed («J» := J) hF hz dt,Fin.sum_univ_two,add_smul,
    neg_smul,mul_smul,smul_add]
  abel

theorem at_cap (hF : ContDiffOn ℝ ∞ F U) (hz : z ∈ U) (i : Pair) :
    HasDerivWithinAt (fun t => row H S i F (t,z.2))
      (row H S i (D J dt F) z +
        (-(∑ k, K H i k z • row H S k F z) + twist H i z • S (F z))) (Icc 0 s) z.1 := by
  refine (D_time («J» := J) (row_smooth H S hF i) hz).congr_deriv ?_
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (smooth H S hF hz i)

theorem contract (A : Sobolev.Gradient 2 W →L[ℝ] V)
    (hF : ContDiffOn ℝ ∞ F U) (hz : z ∈ U) :
    D J dt (fun y => A (grad H S F y)) z - A (grad H S (D J dt F) z) =
      A (D J dt (grad H S F) z - grad H S (D J dt F) z) := by
  rw [D_post («J» := J) A (grad_smooth H S hF) hz, map_sub]

end Curvature.Optical.Massive.Commutator
