import Curvature.Optical.Bootstrap.GraphSource.Regular
import Curvature.Optical.Bootstrap.GraphSource.Product

/-!
# Scalar factors of the incoming Bianchi remainder

Every lower-order entry is a continuous quartic trace with cost
controlled by a constant fixed before the face. The four curvature
inputs have continuous L² paths and bounds in the joint pivot.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open CutTrace (first second sigma betaBar)
open Sharp.Frame (SlabField Smooth Word)
open Massive.Correction.Bilinear (read_list read_apply second_list)

def factorCost (K₀ : ℝ) (r : ℕ) (B : ℝ) :=
  Sharp.PlaneSobolev.C (1/2) * (Massive.FaceTraces.Inputs.cost *
    (Massive.EnergySpace.smoothCost (traceCost K₀) r * |B|))

theorem factorCost_nonneg (K₀ : ℝ) (r : ℕ) (B : ℝ) : 0 ≤ factorCost K₀ r B :=
  mul_nonneg (Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range).le
    (mul_nonneg (zero_le_one.trans Massive.FaceTraces.Inputs.cost_one)
      (mul_nonneg (Massive.EnergySpace.smoothCost_pos _ _).le (abs_nonneg _)))

theorem factor {r : ℕ} {F : SlabField 0 r} (hf : Smooth s F) {B : ℝ}
    (hb : A.setting.energy (A.setting.list F) ≤ ENNReal.ofReal (B*η)) (w : Word (0+r)) :
    Quartic s (fun z => A.setting.list F z w) (factorCost K₀ (0+r) B * η) := by
  have hc := (A.comparison_smooth hf).1
  have hh := Massive.EnergySpace.smoothCost_pos (traceCost K₀) (0+r)
  have he : Sharp.Euclidean.energy s (A.setting.list F) ≤
      ENNReal.ofReal (Massive.EnergySpace.smoothCost (traceCost K₀) (0+r) * |B| * η) := by
    rw [mul_assoc,ENNReal.ofReal_mul hh.le]
    exact hc.trans (mul_le_mul_right (hb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self B) A.positive.le))) _)
  have hη := A.positive
  have ht := quartic (by positivity) (Massive.Commutator.list_smooth A.setting hf).continuousOn
    he C A.duration
  unfold factorCost
  rw [mul_assoc (Sharp.PlaneSobolev.C _),mul_assoc Massive.FaceTraces.Inputs.cost]
  exact ht.entry w

theorem scalar_factor {f : PlaneEvent → ℝ} (hf : Smooth s (scalarField f)) {B : ℝ}
    (hb : A.setting.energy (A.setting.list (scalarField f)) ≤ ENNReal.ofReal (B*η)) :
    Quartic s f (factorCost K₀ (0+0) B * η) := by
  have h := factor A hf hb Fin.elim0
  have he : (fun z => A.setting.list (scalarField f) z Fin.elim0) = f := by
    funext z
    rw [Hodge.Setting.list,Sharp.Frame.components_apply,Tensor.scalar_component,
      scalarField,LinearEquiv.apply_symm_apply]
  rw [he] at h
  exact h

theorem first_factor {F : SlabField 0 1} (hf : Smooth s F) {B : ℝ}
    (hb : A.setting.energy (A.setting.list F) ≤ ENNReal.ofReal (B*η)) (i : Fin 2) :
    Quartic s (first A.setting F i) (factorCost K₀ (0+1) B * η) := by
  have h := factor A hf hb ![i]
  simpa only [← read_apply,read_list] using h

theorem second_factor {F : SlabField 0 2} (hf : Smooth s F) {B : ℝ}
    (hb : A.setting.energy (A.setting.list F) ≤ ENNReal.ofReal (B*η)) (i j : Fin 2) :
    Quartic s (second A.setting F i j) (factorCost K₀ (0+2) B * η) := by
  simpa only [second_list] using factor A hf hb ![i,j]

structure CurvatureInput (s K₀ η : ℝ) (v : PlaneEvent → ℝ) : Prop where
  path : ClassicalPath (s := s) v
  smooth : ContDiffOn ℝ ∞ v (Planar.strip s)
  bulk : eLpNorm v 2 (slab s) ≤ ENNReal.ofReal (fluxCost K₀ * η)

theorem beta_input (i : Fin 2) :
    CurvatureInput s K₀ η (first A.setting A.setting.β i) :=
  ⟨outgoing_path A i,beta_smooth A i,beta_bulk A i⟩

theorem betaBar_input (i : Fin 2) : CurvatureInput s K₀ η (betaBar A.setting i) := by
  refine ⟨beta_path A i,betaBar_smooth A i,(eLpNorm_mono fun z => ?_).trans (incoming_bulk A)⟩
  rw [incoming_eq]
  refine le_trans ?_ (WithLp.norm_snd_le _ _)
  rw [← Complex.norm_real]
  exact PiLp.norm_apply_le (WithLp.toLp 2 fun j => (betaBar A.setting j z : ℂ) : Covector) i

theorem rho_input : CurvatureInput s K₀ η A.setting.ρ :=
  ⟨A.bounds.continuous.rho,rho_smooth A,unweight A
    (le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) A.bounds.flux)⟩

theorem sigma_input : CurvatureInput s K₀ η (sigma A.setting) :=
  ⟨A.bounds.continuous.sigma,sigma_smooth A,unweight A
    (le_trans (le_trans le_add_self le_self_add) A.bounds.flux)⟩

end Curvature.Optical.Bootstrap.GraphSource
