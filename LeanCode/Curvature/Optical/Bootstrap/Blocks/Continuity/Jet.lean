import Curvature.Optical.Bootstrap.Blocks.Continuity.Paths
import Curvature.Sharp.Frame.Endpoint

/-!
# Compact lists and the graph energy in fixed coordinates

For `st:fd112-2:blocks`, pack a value and its two ordinary derivatives
in one real Euclidean space. The pointwise change of these three rows
includes the square root of the area density. Its transpose will give
the coefficients in the dual variational equation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.MovingForm

open Sharp (X)
open Sharp.Frame (Leaf ListSpace)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf
open Heat.Parameter (Lists Joint)
open Sobolev (L2Class axis classicalGradient Hs)

variable {I : Type*} [TopologicalSpace I] {K : ℝ} {r : ℕ}

abbrev Jet (r : ℕ) := PiLp 2 (fun _ : Option (Fin 2) => ListSpace r)
abbrev Domain (r : ℕ) := ↥(Hs.realSpace 1 2 (ListSpace r))

def jet (f : Test r) (x : X) : Jet r :=
  WithLp.toLp 2 fun i => i.elim (f x) (classicalGradient f x)

theorem jet_continuous (f : Test r) : Continuous (jet f) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  cases i with
  | none => exact f.contDiff.continuous
  | some i =>
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ListSpace r) i).comp
      (Sobolev.classicalGradient_continuous (f.contDiff.of_le (by simp)))

theorem jet_zero (f : Test r) {x : X} (hx : x ∉ tsupport f) : jet f x = 0 := by
  apply PiLp.ext
  rintro (_|i)
  · change f x = 0
    exact image_eq_zero_of_notMem_tsupport hx
  · change fderiv ℝ f x (axis i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]

theorem jet_sub (f g : Test r) (x : X) : jet (f-g) x = jet f x - jet g x := by
  apply PiLp.ext
  rintro (_|i)
  · rfl
  · change fderiv ℝ (⇑f - ⇑g) x (axis i) = fderiv ℝ f x (axis i) - fderiv ℝ g x (axis i)
    rw [fderiv_sub (f.contDiff.differentiable (by simp) x)
      (g.contDiff.differentiable (by simp) x),sub_apply]

theorem jet_mem (f : Test r) : MemLp (jet f) 2 volume :=
  (jet_continuous f).memLp_of_hasCompactSupport
    (HasCompactSupport.intro f.hasCompactSupport (fun _ => jet_zero f))

def jetClass (f : Test r) : L2Class 2 (Jet r) := (jet_mem f).toLp _

theorem jet_ae (f : Test r) : ⇑(jetClass f) =ᵐ[volume] jet f :=
  (jet_mem f).coeFn_toLp

private theorem toReal_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← Lp.norm_toLp f hf,Sums.square]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)

theorem jet_norm (f : Test r) {z : Domain r} (hz : ⇑(Hs.realPhysical zero_le_one z) =ᵐ[volume] f) :
    ‖jetClass f‖ = ‖z‖ := by
  have hf : MemLp f 2 volume := f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hg := Sobolev.classicalGradient_memLp (f.contDiff.of_le (by simp)) f.hasCompactSupport 2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sums.square,(Leaf.euclidean_norms f.contDiff f.hasCompactSupport hz).1,
    toReal_square hf,toReal_square hg,
    ← integral_add ((memLp_two_iff_integrable_sq_norm hf.1).mp hf)
      ((memLp_two_iff_integrable_sq_norm hg.1).mp hg)]
  refine integral_congr_ae ?_
  filter_upwards [jet_ae f] with x hx
  rw [hx,PiLp.norm_sq_eq_of_L2,Fintype.sum_option,PiLp.norm_sq_eq_of_L2 _ (classicalGradient f x)]
  rfl

variable (P : Leaf K)

def changeRows (r : ℕ) (x : X) : Jet r →L[ℝ] Jet r :=
  LinearMap.toContinuousLinearMap {
    toFun y := WithLp.toLp 2 fun a => a.elim (y none) fun i =>
      ∑ j, P.P.read x i j • (y (some j) - P.coefficients r x (y none) (axis j))
    map_add' u v := by
      apply PiLp.ext
      rintro (_|i)
      · rfl
      · simp only [Option.elim_some,PiLp.add_apply,map_add,
          add_apply,add_sub_add_comm,smul_add,Finset.sum_add_distrib]
    map_smul' c u := by
      apply PiLp.ext
      rintro (_|i)
      · rfl
      · simp only [Option.elim_some,PiLp.smul_apply,map_smul,
          smul_apply,RingHom.id_apply,← smul_sub,Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }

def transform (r : ℕ) (x : X) : Jet r →L[ℝ] Jet r :=
  √(P.P.ρ x) • changeRows P r x

theorem transform_continuous {L : I → Leaf K}
    (h : Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L) (r : ℕ) :
    Continuous (fun z : I × X => transform (L z.1) r z.2) := by
  refine h.density.sqrt.smul (continuous_clm_apply.mpr fun y => ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  cases a with
  | none => exact continuous_const
  | some i =>
    change Continuous (fun z : I × X =>
      ∑ j, (L z.1).P.read z.2 i j • (y (some j) - (L z.1).correction z.2 (axis j) (y none)))
    refine continuous_finsetSum _ fun j _ =>
      (h.read i j).smul (continuous_const.sub ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w => ?_)
    change Continuous (fun z : I × X => Sharp.Frame.Slot.action
      ((L z.1).omega z.2 (axis j)) (y none) w)
    simp only [Sharp.Frame.Slot.action_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      (h.omega (axis j) _ _).mul continuous_const

theorem transform_energy (f : Test r) (x : X) :
    ‖transform P r x (jet f x)‖^2 = P.P.ρ x * Graph.energy P f x := by
  rw [transform,smul_apply,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (P.P.density_pos x).le,
    PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Graph.energy]
  refine congrArg (P.P.ρ x * ·) (congrArg (‖f x‖^2 + ·) (Finset.sum_congr rfl fun i _ => ?_))
  rw [Graph.direction,map_sum]
  simp only [map_smul]
  rfl

end Curvature.Optical.Massive.MovingForm
