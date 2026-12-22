import Curvature.Optical.Massive.Graph
import Curvature.Sobolev.ComplexTests
import Curvature.Measure.Mollifier.Product

/-!
# Reading the weak frame gradient on a slice

For `st:a16-massive:slice`, the coordinate derivatives of the H¹
input are in chart L². Multiplication by the smooth frame coefficients
is legitimate locally. Test with the product of a scalar test and a
coefficient to recover the two gradient rows almost everywhere.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice.Morrey

open Sharp (X)
open Sobolev Sobolev.VectorDistribution
open Graph.Perturbation (weighted_test test_multiply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]

abbrev value {b : ℝ} (hb : 0 ≤ b) (F : Hs b 2 W) := Hs.physical hb F

def GradientEq (D : Block W) (P : Plane) (F : Hs 1 2 W) (G : L2Class 2 (Gradient 2 W)) : Prop :=
  ∀ (φ : Test 2 ℂ) (i : Fin 2),
    (L1Loc.injection (L1Loc.ofFunction ℂ ((Lp.memLp G).locallyIntegrable (by norm_num)))).val φ i =
    (D.weakGrad P i (Graph.physical zero_le_one F)).val φ

omit [CompleteSpace W] in
theorem weak_axis_eq (i : Fin 2) {f g : X → W} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (h : HasWeakDeriv volume ⊤ [axis i] f g) :
    weakAxisL i (L1Loc.ofFunction ℂ hf) = L1Loc.injection (L1Loc.ofFunction ℂ hg) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  refine Subtype.ext (funext fun φ => ?_)
  rw [L1Loc.injection_ofFunction]
  change (weakAxis i (L1Loc.ofFunction ℂ hf)).val φ = _
  rw [weakAxis_apply]
  have hi := (weakDeriv_iff_complex_tests h.source h.target).mp h φ
  simpa only [testD_cons,testD_nil,List.length_singleton,pow_one,neg_one_smul] using hi.symm

omit [CompleteSpace W] in
theorem weighted_eq (i : Fin 2) {f g : X → W} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (h : HasWeakDeriv volume ⊤ [axis i] f g)
    {b : X → ℝ} (hb : ContDiff ℝ ∞ b) :
    weightedAxis i hb (L1Loc.ofFunction ℂ hf) = L1Loc.injection
      (multiply hb.continuous (.id ℂ W) (L1Loc.ofFunction ℂ hg)) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  refine Subtype.ext (funext fun φ => ?_)
  rw [weighted_test,weak_axis_eq i hf hg h,test_multiply hb]

variable {D : Block W} {P : Plane} {F : Hs 1 2 W} {G : L2Class 2 (Gradient 2 W)}

omit [InnerProductSpace ℂ W] r [IsScalarTower ℝ ℂ W] [CompleteSpace W] in
private theorem component_local (g : L2Class 2 (Gradient 2 W)) (a : Fin 2) :
    LocallyIntegrable (fun x => g x a) :=
  ((memLp_piLp_iff.mp (Lp.memLp g)) a).locallyIntegrable (by norm_num)

theorem GradientEq.component (H : GradientEq D P F G) (a : Fin 2) :
    L1Loc.injection (L1Loc.ofFunction ℂ (component_local G a)) =
      D.weakGrad P a (Graph.physical zero_le_one F) := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [← H φ a,L1Loc.injection_ofFunction,L1Loc.injection_ofFunction]
  have hi := ((Lp.memLp G).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    φ.continuous φ.hasCompactSupport
  let T : Gradient 2 W →L[ℂ] W := PiLp.proj 2 (fun _ : Fin 2 => W) a
  exact (integral_congr_ae (Eventually.of_forall fun x => (T.map_smul (φ x) (G x)).symm)).trans
      (T.integral_comp_comm hi)

theorem GradientEq.row (H : GradientEq D P F G) {g : L2Class 2 (Gradient 2 W)}
    (hw : HasWeakGradient ⊤ (value zero_le_one F) g) (a : Fin 2) :
    ∀ᵐ x ∂volume, G x a =
      (∑ i, P.e x a i • g x i) + spin P x a • D.S (value zero_le_one F x) := by
  let f := value zero_le_one F
  have hf := (Lp.memLp f).locallyIntegrable (by norm_num)
  let Y (i : Fin 2) := L1Loc.ofFunction ℂ (component_local g i)
  let A (i : Fin 2) := multiply (frame_entry P a i).continuous (.id ℂ W) (Y i)
  let B := multiply (spin_smooth P a).continuous D.S (Graph.physical zero_le_one F)
  have he : L1Loc.ofFunction ℂ (component_local G a) = (A 0 + A 1) + B := by
    apply L1Loc.injection_injective
    rw [H.component,Block.weakGrad,Fin.sum_univ_two,LinearMap.add_apply,
      LinearMap.add_apply,LinearMap.comp_apply,map_add,map_add]
    congr 1
    · exact congrArg₂ (· + ·)
        (weighted_eq 0 hf (component_local g 0) (hw.2 0) (frame_entry P a 0))
        (weighted_eq 1 hf (component_local g 1) (hw.2 1) (frame_entry P a 1))
  have h := (L1Loc.repr_ofFunction ℂ (component_local G a)).symm
  rw [he] at h
  have ha (i : Fin 2) : (A i).repr =ᵐ[volume] fun x => P.e x a i • g x i := by
    refine (multiply_ae _ _ _).trans ?_
    exact (L1Loc.repr_ofFunction ℂ (component_local g i)).mono fun x hx =>
      congrArg (P.e x a i • ·) hx
  have hb : B.repr =ᵐ[volume] fun x => spin P x a • D.S (value zero_le_one F x) := by
    refine (multiply_ae _ _ _).trans ?_
    exact (Graph.physical_ae zero_le_one F).mono fun x hx => congrArg
      (fun z => spin P x a • D.S z) hx
  filter_upwards [h,L1Loc.repr_add (A 0 + A 1) B,L1Loc.repr_add (A 0) (A 1),
    ha 0,ha 1,hb] with x hx h₁ h₂ h₃ h₄ h₅
  rw [hx,h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,h₄,h₅,Fin.sum_univ_two]

end Curvature.Optical.Massive.Slice.Morrey
