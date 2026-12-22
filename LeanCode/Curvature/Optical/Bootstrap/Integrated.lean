import Curvature.Optical.Bootstrap.Integrated.Bands
import Curvature.Optical.Bootstrap.Integrated.Lapse
import Curvature.Optical.Bootstrap.Integrated.Increment

/-!
# Integrated estimates on small faces

Lemma `st:fd112-2:integrated`. The time derivative of an energy
input is the weak derivative in the parallel list. For the second
integrand the absolute estimate and continuity hold even when the
bulk sum is infinite. The increment theorem applies to any finite
sum of the resulting integrands.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab Q majorant primitive)
open Sharp.Euclidean (M M_eq SliceGradient energy)
open Sharp.Frame (SlabField Smooth Slab ListSpace)
open Sobolev (L2Class Gradient HasWeakDeriv HasWeakGradient classicalGradient axis)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Euclidean (Output)
open Massive (Family Projection Ambient Admissible Xq)
open Massive.EnergyProduct (restrict fourier_eq)
open Massive.EnergySpace (smoothCost smoothCost_pos)
open Integrated (term dnCost derivativeCost coeffCost)

variable {s h η K₀ : ℝ} {C : Cutoff} {p : Profiles}
    {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ι → ℕ} {u w : κ → ℕ}

namespace SmallFace

variable {A : SmallFace C p K₀ h η s} {R : A.family.Bundle a b} {S : A.family.Bundle u w}
    {f : PlaneEvent → Ambient a b} {g : PlaneEvent → Ambient u w}

theorem integrated_energy (B : Ambient a b →L[ℝ] Ambient u w →L[ℝ] E)
    (d : Massive.EnergySpace.Data A.family R f) (e : Massive.EnergySpace.Data A.family S g) :
    let F := term B f e.components.derivative
    LocallyIntegrable F (slab s) ∧ Output s F ∧
    A.besov (A.primitive F) ≤ ENNReal.ofReal (derivativeCost B) *
      ENNReal.ofReal (Massive.EnergySpace.cost (massiveCost K₀) a b) *
      ENNReal.ofReal (Massive.EnergySpace.cost (massiveCost K₀) u w) * d.size * e.size := by
  obtain ⟨hi,ho,hb⟩ := Integrated.derivative C B A.duration d.components e.components
  exact ⟨hi.locallyIntegrable,ho,hb.trans
    ((mul_le_mul' (mul_le_mul_right d.euclidean _) e.euclidean).trans_eq (by ring))⟩

theorem integrated_coefficient (A : SmallFace C p K₀ h η s)
    (B : V →L[ℝ] W →L[ℝ] E) {v : PlaneEvent → V} {w : PlaneEvent → W}
    (hv : ContDiffOn ℝ ∞ v (Planar.strip s)) (hm : M s v < ⊤)
    (hw : MemLp w 2 (slab s)) :
    let F := term B v w
    LocallyIntegrable F (slab s) ∧ Output s F ∧
      (⨆ t ∈ Icc 0 s, eLpNorm (fun x => A.primitive F (t,x)) 2 volume) ≤
        ‖B‖ₑ * Q s v * eLpNorm w 2 (slab s) ∧
      (Xq C .two (restrict s w) < ⊤ →
        A.besov (A.primitive F) ≤ ENNReal.ofReal (coeffCost B) * M s v * Xq C .two (restrict s w)) :=
  Integrated.coefficient C B A.duration (by rw [Sharp.slab_closed]; exact hv.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)) hm hw

theorem multiplier_energy (A : SmallFace C p K₀ h η s)
    {v : PlaneEvent → V} (hv : energy s v < ⊤) :
    M s v ≤ energy s v + Q s v ∧
    M s (fun z => A.setting.n z • v z) ≤
      (1 + ENNReal.ofReal (dnCost K₀)) * energy s v + Q s v := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨e,he⟩ := (Sharp.Euclidean.energy_finite_iff _).mp hv
  have hh := e.sliceGradient.congr he.symm EventuallyEq.rfl
  have hg := e.v_mem.ae_eq he.symm
  obtain ⟨G,hG,hb⟩ := A.derivative_product hg hh
  have hl : eLpNorm e.dx 2 (slab s) ≤ e.size := le_trans (le_trans le_add_self le_self_add) le_self_add
  have hw : eLpNorm v 2 (slab s) ≤ e.size :=
    (eLpNorm_congr_ae he).trans_le (le_trans le_add_self le_self_add)
  rw [M_eq hh,M_eq hG,Sharp.Euclidean.energy_of_ae he,one_add_mul]
  exact ⟨add_le_add_left hl _,add_le_add (hb.trans (add_le_add hl (mul_le_mul_right hw _)))
    (A.ray_smul v)⟩

theorem multiplier_field
    (d : Massive.EnergySpace.Data A.family R f) :
    M s f ≤ ENNReal.ofReal (Massive.EnergySpace.cost (massiveCost K₀) a b) * d.size + Q s f ∧
    M s (fun z => A.setting.n z • f z) ≤
      (1 + ENNReal.ofReal (dnCost K₀)) *
      ENNReal.ofReal (Massive.EnergySpace.cost (massiveCost K₀) a b) * d.size + Q s f := by
  have hv := d.euclidean.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top d.finite)
  obtain ⟨h₁,h₂⟩ := A.multiplier_energy hv
  rw [mul_assoc]
  exact ⟨h₁.trans (add_le_add_left d.euclidean _),
    h₂.trans (add_le_add_left (mul_le_mul_right d.euclidean _) _)⟩

theorem multiplier_smooth (A : SmallFace C p K₀ h η s)
    {i j : ℕ} {F : SlabField i j} (hf : Smooth s F)
    (he : A.setting.energy (A.setting.list F) < ⊤) :
    let v := A.setting.list F
    let N := ENNReal.ofReal (smoothCost (traceCost K₀) (i+j))
    M s v ≤ N * A.setting.energy v + Q s v ∧
    M s (fun z => A.setting.n z • v z) ≤
      (1 + ENNReal.ofReal (dnCost K₀)) * N * A.setting.energy v + Q s v := by
  have hh := (Massive.EnergySpace.smooth A.setting A.planar A.metric
    (fun _ _ => rfl) (fun _ _ => rfl) A.coordinates hf).1
  obtain ⟨h₁,h₂⟩ := A.multiplier_energy
    (hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he))
  exact ⟨h₁.trans (add_le_add_left hh _),h₂.trans (add_le_add_left
    ((mul_le_mul_right hh _).trans_eq (mul_assoc ..).symm) _)⟩

end SmallFace
end Curvature.Optical.Bootstrap
