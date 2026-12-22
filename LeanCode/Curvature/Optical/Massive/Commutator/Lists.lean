import Curvature.Optical.Massive.Commutator.Smooth
import Curvature.Optical.Massive.Setting

/-!
# The gradient in the given parallel lists

Identify the generic component operator with the Hodge gradient on
every real or complex tensor list and with the block gradient on the
complex fixed fibres. A covector uses minus the transposed rotation,
the same matrix as the metric-dual vector.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Commutator

open Sharp (X)
open CutTrace (Base Pair entry first second coefficient rotation)
open SectionCurl.Commutator (strip D Z D_space slice)
open Heat.Parameter (Time)


variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M) {z : Base}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "U" => ClosedData.cylinder 0 s X

theorem connection_eq (t : Time s) (x : X) (i : Pair) :
    connection H i (t,x) = spin (atTime H t) x i := by
  rw [Plane.spin_expand]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : Sharp.Frame.basis j = Sobolev.axis j := by simp [Sharp.Frame.basis,Sobolev.axis]
  rw [rotation,hb]
  rfl

theorem row_eq (S : W →L[ℝ] W) {F : Base → W} (hF : ContDiffOn ℝ ∞ F U)
    (t : Time s) (x : X) (i : Pair) :
    row H S i F (t,x) =
      fderiv ℝ (slice F t) x (H.e t x i) + spin (atTime H t) x i • S (F (t,x)) := by
  have hz : ((t:ℝ),x) ∈ U := ClosedData.mem t.property
  have he := congrArg (fderiv ℝ (slice F t) x) (Sobolev.sum_coord_axis (H.e t x i))
  rw [map_sum] at he
  simp only [map_smul] at he
  rw [row,connection_eq,← he]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by
    rw [D_space («J» := J) hF hz]
    rfl)

theorem block_gradient [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] (B : Block W)
    {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) (t : Time s) (x : X) :
    grad H (B.S.restrictScalars ℝ) F (t,x) =
      B.grad (atTime H t) (slice F t) x := by
  apply PiLp.ext
  intro i
  exact row_eq H _ hF t x i

theorem block_expression [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] (B : Block W)
    {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) (t : Time s) (x : X) :
    B.A (grad H (B.S.restrictScalars ℝ) F (t,x)) =
      B.expr (atTime H t) (slice F t) x := by
  rw [block_gradient H B hF]
  rfl

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

def tensorS (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    Hodge.Components 𝕜 r →L[ℝ] Hodge.Components 𝕜 r :=
  LinearMap.toContinuousLinearMap {
    toFun u := -Hodge.Components.action turn u
    map_add' u v := by rw [Hodge.Components.action_add, neg_add]
    map_smul' c u := by
      rw [RingHom.id_apply, smul_neg]
      apply congrArg Neg.neg
      apply PiLp.ext
      intro w
      simp only [Hodge.Components.action_apply,PiLp.smul_apply,Finset.smul_sum,smul_comm _ c] }

theorem tensorS_apply (u : Hodge.Components 𝕜 r) (w : Sharp.Frame.Word r) :
    tensorS 𝕜 r u w = ∑ k, ∑ j, turn (w k) j • u (Function.update w k j) := by
  change (-Hodge.Components.action turn u) w = _
  rw [PiLp.neg_apply,Hodge.Components.action_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [← neg_smul, turn_skew,neg_neg]

theorem omega (t : Time s) (x : X) (i j k : Pair) :
    H.omega t.property i j k x =
      spin (atTime H t) x i * turn j k := by
  have h := (atTime H t).omega_cov x ((atTime H t).field i) j k
  refine h.symm.trans ?_
  exact omega_eq (atTime H t) x _ _ _

theorem tensor_gradient {F : Base → Hodge.Components 𝕜 r} (hF : ContDiffOn ℝ ∞ F U)
    (t : Time s) (x : X) :
    grad H (tensorS 𝕜 r) F (t,x) = H.grad t.property (slice F t) x := by
  apply PiLp.ext
  intro i
  change row H (tensorS 𝕜 r) i F (t,x) = H.conn t.property (slice F t) x i
  rw [row_eq H _ hF, Hodge.Setting.conn, sub_eq_add_neg]
  change _ + _ • -Hodge.Components.action turn (F (t,x)) = _
  rw [smul_neg]
  congr 2
  apply PiLp.ext
  intro w
  simp only [Hodge.Components.action_apply, PiLp.smul_apply, Finset.smul_sum, omega H t, mul_smul]
  rfl

end Curvature.Optical.Massive.Commutator
