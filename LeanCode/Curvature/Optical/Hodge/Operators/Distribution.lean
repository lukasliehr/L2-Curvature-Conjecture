import Curvature.Optical.Hodge.Operators.Direction
import Curvature.Sharp.Frame.Density.Leaf

/-!
# Distributional covariant gradient of the inverse

For `st:hodge:operators`, take one vector distribution per covector
component. In the fixed chart the reference measure for distributions
is Lebesgue measure. Area classes have unique local representatives up
to Lebesgue null sets. The formula agrees with the classical frame
gradient on every smooth input.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {K : ℝ} {N : ℝ≥0∞} (L : Leaf K N)

omit [InnerProductSpace ℂ W] in
theorem volume_mem (u : Area L W) : MemLp u 2 volume :=
  ⟨(Lp.memLp u).1.mono_ac L.P.volume_ac,
    (Sharp.Frame.leaf_two L.P u).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).2)⟩

def localClass : Area L W →ₗ[ℂ] L1Loc 2 ℂ W where
  toFun u := L1Loc.ofFunction ℂ ((volume_mem L u).locallyIntegrable (by norm_num))
  map_add' u v := by
    apply L1Loc.ext
    refine (L1Loc.repr_ofFunction ℂ _).trans (((Lp.coeFn_add u v).filter_mono L.P.volume_ac.ae_le).trans ?_)
    exact ((L1Loc.repr_ofFunction ℂ _).add (L1Loc.repr_ofFunction ℂ _)).symm.trans
      (L1Loc.repr_add _ _).symm
  map_smul' c u := by
    apply L1Loc.ext
    refine (L1Loc.repr_ofFunction ℂ _).trans (((Lp.coeFn_smul c u).filter_mono L.P.volume_ac.ae_le).trans ?_)
    refine EventuallyEq.trans ?_ (L1Loc.repr_smul c _).symm
    exact (L1Loc.repr_ofFunction ℂ ((volume_mem L u).locallyIntegrable (by norm_num))).symm.mono
      fun _ he => congrArg (c • ·) he

theorem localClass_ae (u : Area L W) : (localClass L u).repr =ᵐ[volume] u :=
  L1Loc.repr_ofFunction ℂ ((volume_mem L u).locallyIntegrable (by norm_num))

theorem frame_entry (L : Coordinates) (i a : Fin 2) : ContDiff ℝ ∞ (fun x => L.e x i a) :=
  (EuclideanSpace.proj a : X →L[ℝ] ℝ).contDiff.comp (L.smooth i)

namespace Block

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (D : Block W)

section
variable (L : Coordinates)

def weakGrad (i : Fin 2) : L1Loc 2 ℂ W →ₗ[ℂ] Space 2 ℂ W :=
  (∑ a, weightedAxis a (frame_entry L i a)) +
    L1Loc.injection.toLinearMap.comp (multiply (spin_smooth L i).continuous D.S)

theorem weakGrad_smooth (i : Fin 2) {u : X → W} (hu : ContDiff ℝ ∞ u) :
    D.weakGrad L i (L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable) =
    L1Loc.injection (L1Loc.ofFunction ℂ
      (((contDiff_piLp 2).mp (D.grad_smooth L hu) i).continuous.locallyIntegrable)) := by
  simp only [weakGrad,Fin.sum_univ_two,LinearMap.add_apply,weightedAxis_smooth _ _ hu,
    LinearMap.comp_apply,ContinuousLinearMap.coe_coe,multiply_ofFunction _ _ hu.continuous,
    ← map_add]
  apply congrArg L1Loc.injection
  apply L1Loc.ext
  refine (L1Loc.repr_add _ _).trans (EventuallyEq.trans ?_ (L1Loc.repr_ofFunction ℂ _).symm)
  refine ((L1Loc.repr_add _ _).add (L1Loc.repr_ofFunction ℂ _)).trans ?_
  refine (((L1Loc.repr_ofFunction ℂ _).add (L1Loc.repr_ofFunction ℂ _)).add
    EventuallyEq.rfl).trans ?_
  exact Eventually.of_forall fun x => by
    have hv := congrArg (fderiv ℝ u x) (sum_coord_axis (L.e x i))
    rw [Fin.sum_univ_two,map_add,map_smul,map_smul] at hv
    simp only [Pi.add_apply,Pi.smul_apply',Function.comp_apply,grad_apply,hv]

end

variable (hc : (D.core L).IsClosable) (hb : Function.Bijective (D.M L hc))

def R : Area L W →ₗ[ℂ] (Fin 2 → Space 2 ℂ W) :=
  LinearMap.pi fun i => (D.weakGrad L i).comp ((localClass L).comp (D.B L hc hb))

theorem R_apply (v : Area L W) (i : Fin 2) :
    D.R L hc hb v i = D.weakGrad L i (localClass L (D.B L hc hb v)) := rfl

theorem R_smooth (v : Area L W) {u : X → W} (hu : ContDiff ℝ ∞ u)
    (he : ⇑(D.B L hc hb v) =ᵐ[L.P.μ] u) (i : Fin 2) (φ : Test 2 ℂ) :
    (D.R L hc hb v i).val φ = ∫ x, φ x • D.grad L u x i := by
  have hh : localClass L (D.B L hc hb v) = L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable :=
    L1Loc.ext ((localClass_ae L _).trans
      ((he.filter_mono L.P.volume_ac.ae_le).trans (L1Loc.repr_ofFunction ℂ _).symm))
  rw [D.R_apply,hh,D.weakGrad_smooth L i hu,L1Loc.injection_ofFunction]

end Block
end Curvature.Optical.Massive
