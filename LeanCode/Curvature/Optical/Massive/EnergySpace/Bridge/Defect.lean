import Curvature.Optical.Massive.EnergySpace.Bridge.Transform

/-!
# The pointwise zeroth-order difference of the two test formulas

After cancellation of the principal terms this difference
depends only on the value of the field. Compact smooth
fields therefore suffice to determine it.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Bridge

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)
open FaceTraces.Inputs (grad grad_eq grad_smooth weak_space adjoint_continuous)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Leaves C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹) {r : ℕ}

local notation "V" => ListSpace r
local notation "W" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def defect (Z : Test s r) (c : V) (z : Base) :=
  D.J z • ⟪D.slabAdjoint Z z,c⟫_ℝ +
    ∑ i, (⟪tests D Z i z,(shift (D.family hc) r).B z c i⟫_ℝ +
      ⟪testD [dir i] (tests D Z i) z,c⟫_ℝ)

theorem defect_continuous (Z : Test s r) (c : V) :
    ContinuousOn (defect D hc Z c) (Strip s) := by
  refine (D.J_smooth.continuousOn.smul ((adjoint_continuous D.toSetting Z.contDiff).inner
    continuousOn_const)).add (continuousOn_finsetSum _ fun i _ => ?_)
  have ha := ((shift (D.family hc) r).continuous.clm_apply (continuousOn_const (c := c)))
  exact ((tests D Z i).continuous.continuousOn.inner
    ((PiLp.continuous_apply 2 _ i).comp_continuousOn ha)).add
    ((testD [dir i] (tests D Z i)).continuous.continuousOn.inner continuousOn_const)

theorem defect_smul (Z : Test s r) (c : V) (a : ℝ) (z : Base) :
    defect D hc Z (a • c) z = a • defect D hc Z c z := by
  simp only [defect,map_smul,PiLp.smul_apply,real_inner_smul_right,smul_eq_mul,
    Finset.mul_sum,mul_add]
  ring

theorem difference (Z : Test s r) (v : Base → V) (w : Base → W)
    {z : Base} (hz : z ∈ (openSlab s : Set Base)) :
    D.J z • ⟪Z z,frame (D.family hc) w z⟫_ℝ - D.J z • ⟪D.slabAdjoint Z z,v z⟫_ℝ =
      pairing (tests D Z) v (w + (shift (D.family hc) r).apply v) z - defect D hc Z (v z) z := by
  have hh : D.J z • ⟪Z z,frame (D.family hc) w z⟫_ℝ =
      ∑ a, ⟪tests D Z a z,w z a⟫_ℝ := principal D Z hz (w z)
  rw [hh]
  simp only [pairing,Pi.add_apply,PiLp.add_apply,Shift.apply,inner_add_right,
    Finset.sum_add_distrib,defect]
  abel

theorem rows_frame (v : Base → V) {z : Base} (hz : z ∈ Strip s) :
    frame (D.family hc) (Face.rows D hc v) z = grad D.toSetting v z := by
  rcases z with ⟨t,x⟩
  let τ : Heat.Parameter.Time s := ⟨t,hz.1⟩
  have ht : clock (D.family hc) t = τ := clock_eq (D.family hc) τ
  let A := (Face.L D hc τ).derivative (fun y => v (t,y)) x
  have he (i) : Face.rows D hc v (t,x) i = A (axis i) := by
    unfold Face.rows
    simp only [ht]
    rfl
  rw [grad_eq D.toSetting v hz.1 x]
  apply PiLp.ext
  intro i
  refine Eq.trans ?_ (Face.derivative D hc τ (fun y => v (t,y)) x i)
  change (∑ j, D.e t x i j • Face.rows D hc v (t,x) j) = A (D.e t x i)
  simp only [he]
  conv_rhs => rw [← Sobolev.sum_coord_axis (D.e t x i),map_sum]
  simp only [map_smul]

theorem ae_open (s : ℝ) : ∀ᵐ z ∂slab s, z ∈ (openSlab s : Set Base) := by
  rw [Sharp.slab_open]
  exact ae_restrict_mem (openSlab s).isOpen.measurableSet

theorem smooth_integral (Z : Test s r) {v : Base → V} (hv : ContDiffOn ℝ ∞ v (Strip s)) :
    (∫ z, defect D hc Z (v z) z ∂slab s) = 0 := by
  let w := Face.rows D hc v
  let g := w + (shift (D.family hc) r).apply v
  have hw : ∀ i, HasWeakDeriv volume (openSlab s) [dir i] v (fun z => g z i) :=
    Face.weak D hc hv
  obtain ⟨hi,hj,he⟩ := weak_space D.toSetting hv Z
  have hp := pairing_mem (tests D Z) (hw 0).source fun i => (hw i).target
  have hh : (fun z => defect D hc Z (v z) z) =ᵐ[slab s] fun z =>
      pairing (tests D Z) v g z - (D.J z • ⟪Z z,grad D.toSetting v z⟫_ℝ -
        D.J z • ⟪D.slabAdjoint Z z,v z⟫_ℝ) := by
    filter_upwards [ae_open s] with z hz
    have e := difference D hc Z v w hz
    rw [show frame (D.family hc) w z = grad D.toSetting v z from
      rows_frame D hc v (Planar.open_subset hz)] at e
    rw [e]
    exact (sub_sub_cancel _ _).symm
  rw [integral_congr_ae hh,integral_sub hp,integral_sub hi hj,he,sub_self,sub_zero]
  exact pairing_zero (tests D Z) hw
  exact hi.sub hj

theorem defect_zero (Z : Test s r) (c : V) {z : Base} (hz : z ∈ (openSlab s : Set Base)) :
    defect D hc Z c z = 0 := by
  have hh := (defect_continuous D hc Z c).mono Planar.open_subset
  have he : defect D hc Z c =ᵐ[volume.restrict (openSlab s : Set Base)] 0 := by
    apply Sobolev.test_separation (hh.locallyIntegrableOn (openSlab s).isOpen.measurableSet)
    intro φ
    rw [← Sharp.slab_open]
    have h := smooth_integral D hc Z (v := fun z => φ z • c)
      (φ.contDiff.contDiffOn.smul contDiffOn_const)
    simpa only [defect_smul] using h
  exact Measure.eqOn_open_of_ae_eq he (openSlab s).isOpen hh continuousOn_const hz

end Curvature.Optical.Massive.EnergySpace.Bridge
