import Curvature.Optical.Massive.Graph.Pivot
import Curvature.Optical.Massive.Graph.Abstract
import Curvature.Optical.Massive.Rows.Symmetry

/-!
# Relating Fourier shifts to the compact core

Lemma `st:fd110-1:graph`. A Fourier realization of a shifted
differential expression determines the closed graph on the positive
order endpoint. Approximation from compact smooth inputs proves the
inclusion into the closed graph. Surjectivity of the opposite shift
will supply the inverse inclusion.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

set_option maxHeartbeats 500000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η : ℝ} {D : Block W} {P : Small C₀ h η}

structure Shifted (D : Block W) (P : Small C₀ h η) (a b : ℝ) (c : ℂ) where
  nonneg : 0 ≤ b
  e : Hs b 2 W ≃L[ℂ] Hs a 2 W
  forward : ‖e.toContinuousLinearMap‖ ≤ 3/2
  inverse : ‖e.symm.toContinuousLinearMap‖ ≤ 2
  equation : ∀ u, complexInjection a (e u) =
    D.weakExpr P.toPlane (physical nonneg u) + c • complexInjection b u

structure Derivative (D : Block W) (P : Small C₀ h η) (a b C : ℝ) where
  nonneg : 0 ≤ b
  G : Fin 2 → Hs b 2 W →L[ℂ] Hs a 2 W
  bound : ∀ i, ‖G i‖ ≤ C
  equation : ∀ i u, complexInjection a (G i u) =
    D.weakGrad P.toPlane i (physical nonneg u)

structure Models (D : Block W) (P : Small C₀ h η) (C : ℝ) where
  plus : Shifted D P 0 1 Complex.I
  minus : Shifted D P 0 1 (-Complex.I)
  halfPlus : Shifted D P (-(1/2)) (1/2) Complex.I
  halfMinus : Shifted D P (-(1/2)) (1/2) (-Complex.I)
  gradient : Derivative D P 0 1 C
  halfGradient : Derivative D P (-(1/2)) (1/2) C

local notation "V" => Area P.toPlane W

def Solves (D : Block W) (P : Small C₀ h η) (u v : Area P.toPlane W) : Prop :=
  D.weakExpr P.toPlane (localClass P.leaf u) = L1Loc.injection (localClass P.leaf v)

omit [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem localClass_smooth {u : X → W} (hu : ContDiff ℝ ∞ u) {z : V}
    (he : ⇑z =ᵐ[P.area] u) :
    localClass P.leaf z = L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable :=
  L1Loc.ext ((localClass_ae P.leaf z).trans (EventuallyEq.trans
    (P.plane.ae_iff.mp he) (L1Loc.repr_ofFunction ℂ _).symm))

theorem Solves.smooth {z w : V} (hs : Solves D P z w) {u : X → W} (hu : ContDiff ℝ ∞ u)
    (he : ⇑z =ᵐ[P.area] u) : ⇑w =ᵐ[P.area] D.expr P.toPlane u := by
  rw [Solves,localClass_smooth hu he,D.weakExpr_smooth P.toPlane hu] at hs
  have hh := L1Loc.injection_injective hs
  apply P.plane.ae_iff.mpr
  refine (localClass_ae P.leaf w).symm.trans ?_
  rw [← hh]
  exact L1Loc.repr_ofFunction ℂ (D.expr_smooth P.toPlane hu).continuous.locallyIntegrable

namespace Shifted

variable {c : ℂ} (S : Shifted D P 0 1 c)

/-- The target is equipped with area measure. -/
def area : Hs 1 2 W ≃L[ℂ] V := S.e.trans (zero P).symm

theorem area_le (u : Hs 1 2 W) : ‖S.area u‖ ≤ 3 * ‖u‖ := by
  have he : ‖S.e u‖ ≤ 3 / 2 * ‖u‖ :=
    S.e.toContinuousLinearMap.le_of_opNorm_le S.forward u
  exact (unzero_le P (S.e u)).trans (by linarith)

theorem inverse_le (z : V) : ‖S.area.symm z‖ ≤ 4 * ‖z‖ := by
  have he : ‖S.e.symm (zero P z)‖ ≤ 2 * ‖zero P z‖ :=
    S.e.symm.toContinuousLinearMap.le_of_opNorm_le S.inverse _
  exact he.trans (by linarith [zero_le P z])

theorem solves (u : Hs 1 2 W) :
    Solves D P (write P zero_le_one u) (S.area u - c • write P zero_le_one u) := by
  have he : S.e u = zero P (S.area u) := ((zero P).apply_symm_apply _).symm
  have hh := S.equation u
  rw [he,zero_injection,← physical_as zero_le_one] at hh
  erw [Solves,map_sub,map_smul,map_sub,map_smul,write_local,hh,add_sub_cancel_right]

theorem graph (hd : D.Clifford) (u : Hs 1 2 W) :
    (write P zero_le_one u,S.area u - c • write P zero_le_one u) ∈ (D.core P.toPlane).closure.graph := by
  have hc : IsClosed {v | (write P zero_le_one v,S.area v - c • write P zero_le_one v) ∈
      (D.core P.toPlane).closure.graph} :=
    (hd.closable P.toPlane).closure_isClosed.preimage
      ((write P zero_le_one).continuous.prodMk
        (S.area.continuous.sub ((continuous_const (y := c)).smul (write P zero_le_one).continuous)))
  refine closure_minimal ?_ hc (physical_dense zero_le_one u)
  rintro v ⟨f,hf,hk,he⟩
  have hv : ⇑(write P zero_le_one v) =ᵐ[P.area] f :=
    (unread_ae P _).trans (P.plane.ae_iff.mpr he)
  exact (LinearPMap.le_graph_of_le (D.core P.toPlane).le_closure)
    ((D.mem_graph_core P.toPlane).mpr ⟨f,hf,hk,hv,(S.solves v).smooth hf hv⟩)

theorem shift_graph (hd : D.Clifford) (u : Hs 1 2 W) :
    (write P zero_le_one u,S.area u) ∈ (shift (D.core P.toPlane).closure c).graph := by
  obtain ⟨z,hz,hz'⟩ := (D.core P.toPlane).closure.mem_graph_iff.mp (S.graph hd u)
  refine (shift _ _).mem_graph_iff.mpr ⟨z,hz,?_⟩
  change z.val = write P zero_le_one u at hz
  change (D.core P.toPlane).closure z = S.area u - c • write P zero_le_one u at hz'
  rw [shift_apply,hz,hz',sub_add_cancel]

include S in
theorem onto (hd : D.Clifford) : Function.Surjective (shift (D.core P.toPlane).closure c) := by
  intro z
  have hh := S.shift_graph hd (S.area.symm z)
  rw [S.area.apply_symm_apply] at hh
  obtain ⟨u,_,hu⟩ := (shift _ _).mem_graph_iff.mp hh
  exact ⟨u,hu⟩

end Shifted
end Curvature.Optical.Massive.Graph
