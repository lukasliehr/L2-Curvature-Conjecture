import Curvature.Optical.Bootstrap.GraphPair.Pairing.Basic
import Curvature.Optical.Bootstrap.GraphPair.Inverse.Weak
import Curvature.Optical.Massive.Graph.Maximal

/-!
# Transposition against compact tests on a cut

For step 3 of `st:fd113-1:graph-pair`, use the adjoint identity
on the test side. Approximate the other input in area L² and pass
its differential expression to the limit in chart distributions.
Only local integrability is needed for the resulting right hand side.
-/

open Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical

open Sharp (X Cutoff)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (L1Loc)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Massive.Graph.Pairing

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η : ℝ} (P : Small C₀ h η) {f : X → W} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ W)

omit [FiniteDimensional ℂ W] in
theorem pair_local (u : L1Loc 2 ℂ W) :
    Integrable (fun x => P.J x • ⟪f x,u.repr x⟫_ℂ) volume ∧
    pair P hf hk e (L1Loc.injection u) = ∫ x, P.J x • ⟪f x,u.repr x⟫_ℂ := by
  let F (i : ι) (x : X) := test P hf hk (e i) x • u.repr x
  have hi (i : ι) : Integrable (F i) :=
    u.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (test P hf hk (e i)).continuous (test P hf hk (e i)).hasCompactSupport
  have he (i : ι) : ⟪e i,(L1Loc.injection u).val (test P hf hk (e i))⟫_ℂ =
      ∫ x, ⟪e i,F i x⟫_ℂ := by
    rw [L1Loc.injection_apply,integral_inner (hi i)]
  have hs (x : X) : P.J x • ⟪f x,u.repr x⟫_ℂ = ∑ i, ⟪e i,F i x⟫_ℂ := by
    simp only [F,test_apply,inner_smul_right,mul_assoc,← Finset.mul_sum,e.sum_inner_mul_inner,
      Complex.real_smul]
  simp_rw [hs]
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).const_inner (e i)),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).const_inner (e i))]
  exact Finset.sum_congr rfl fun i _ => he i

variable {D : Block W}
local notation "V" => Area P.toPlane W

theorem pair_weak (hd : D.Clifford) {v w : V} (hv : ⇑v =ᵐ[P.area] f)
    (hw : Solves D P v w) (z : V) :
    pair P hf hk e (D.weakExpr P.toPlane (localClass P.leaf z)) = ⟪w,z⟫_ℂ := by
  have hc : IsClosed {y : V | pair P hf hk e (D.weakExpr P.toPlane (localClass P.leaf y)) =
      ⟪w,y⟫_ℂ} := isClosed_eq ((pair_continuous P hf hk e).comp (expr_continuous D P))
        (continuous_const.inner continuous_id)
  refine closure_minimal ?_ hc (D.dense_core P.toPlane z)
  intro y hy
  let ψ : (D.core P.toPlane).domain := ⟨y,hy⟩
  change pair P hf hk e (D.weakExpr P.toPlane (localClass P.leaf ψ.val)) = ⟪w,ψ.val⟫_ℂ
  rw [show D.weakExpr P.toPlane (localClass P.leaf ψ.val) = _ from solves_core D P ψ,
    pair_area P hf hk e hv]
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hw.formal hd ψ)

theorem pair_shifted (hd : D.Clifford) (S : Shifted D P 0 1 (-Complex.I))
    (φ : Hs 1 2 W) (hφ : ⇑(Hs.physical zero_le_one φ) =ᵐ[volume] f) (z : V) :
    pair P hf hk e (D.weakExpr P.toPlane (localClass P.leaf z) +
      Complex.I • L1Loc.injection (localClass P.leaf z)) = ⟪S.area φ,z⟫_ℂ := by
  have hv : ⇑(write P zero_le_one φ) =ᵐ[P.area] f :=
    (unread_ae P _).trans (P.plane.ae_iff.mpr hφ)
  have he (a b : Sobolev.VectorDistribution.Space 2 ℂ W) :
      pair P hf hk e (a + Complex.I • b) =
        pair P hf hk e a + Complex.I * pair P hf hk e b := by
    simp only [pair,Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,
      inner_add_right,inner_smul_right,Finset.sum_add_distrib,Finset.mul_sum]
  rw [he,pair_weak P hf hk e hd hv (S.solves φ),pair_area P hf hk e hv,inner_sub_left,
    inner_smul_left,map_neg,Complex.conj_I,neg_neg,sub_add_cancel]

end Massive.Graph.Pairing

namespace Bootstrap.GraphPair

open Heat (Profiles)
open Heat.Parameter (Time)
open Massive (W₁ block₁ clifford₁ localClass localClass_ae)
open Massive.Graph (Models read unread_ae)
open Massive.Graph.Pairing (pair_local pair_shifted)
open Massive.Slice (list list_ae)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "P" => A.family.slice

theorem test_integrable (t : Time s) (u : L1Loc 2 ℂ W₁) {f : X → W₁}
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (fun x => A.setting.J (t,x) • ⟪f x,u.repr x⟫_ℂ) volume :=
  (pair_local (P t) hf hk (stdOrthonormalBasis ℂ W₁) u).1

theorem dual_test (t : Time s) (z : L2Class 2 W₁) (u : L1Loc 2 ℂ W₁)
    (he : block₁.weakExpr (P t).toPlane (list z) + Complex.I • L1Loc.injection (list z) =
      L1Loc.injection u)
    {φ : Hs 1 2 W₁} {f : X → W₁} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hφ : ⇑(Hs.physical zero_le_one φ) =ᵐ[volume] f) :
    dual A M t z φ = ∫ x, A.setting.J (t,x) • ⟪f x,u.repr x⟫_ℂ := by
  let e := stdOrthonormalBasis ℂ W₁
  have hz : localClass (P t).leaf ((read (P t)).symm z) = list z :=
    L1Loc.ext ((localClass_ae _ _).trans (EventuallyEq.trans
      ((P t).plane.ae_iff.mp (unread_ae (P t) z)) (list_ae z).symm))
  have h := pair_shifted (P t) hf hk e clifford₁ (M t).minus φ hφ ((read (P t)).symm z)
  rw [hz,he] at h
  exact h.symm.trans (pair_local (P t) hf hk e u).2

end Bootstrap.GraphPair
end Curvature.Optical
