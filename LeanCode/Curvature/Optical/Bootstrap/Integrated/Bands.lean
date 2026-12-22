import Curvature.Optical.Bootstrap.Integrated.Primitive
import Curvature.Optical.Bootstrap.Low
import Curvature.Optical.Massive.EnergySpace.Contract

/-!
# Integrated derivative and coefficient estimates

The output Fourier sum uses the essential time supremum. The bulk
input sum is read on a.e. spatial classes with the fixed cutoff.
A change of the joint representative leaves every primitive slice
unchanged in the spatial pivot.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Integrated

open Sharp (X Cutoff xt time slab Q majorant primitive)
open Sharp.Euclidean (M M_eq SliceGradient energy)
open Planar.Euclidean (Output mass real_derivative real_multiplier multiplierCost)
open Planar.Bands (realFourier)
open Massive (Family Projection Ambient Admissible Xq)
open Massive.EnergySpace (components_iff)
open Massive.EnergyProduct (restrict fourier_eq)
open Fourier.ProductL2 (slice slice_of_ae)
open Heat (Profiles)

variable {s : ℝ} {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (C : Cutoff) (B : V →L[ℝ] W →L[ℝ] E) {v : ℝ × X → V} {w : ℝ × X → W}

omit [FiniteDimensional ℝ E] in
theorem output_eq {f g : PlaneEvent → E} (hf : Output s f) (he : f =ᵐ[slab s] g) :
    ∀ t ∈ Icc 0 s, slice volume (primitive s g) t = slice volume (primitive s f) t := by
  intro t ht
  apply slice_of_ae
  filter_upwards [Sharp.primitive_congr he,hf.slice_ae ht] with x hx hv
  exact (hx t).symm.trans hv.symm

theorem fourier_congr {f g : PlaneEvent → E} (hf : Output s f) (he : f =ᵐ[slab s] g) :
    realFourier C ⊤ s (primitive s g) = realFourier C ⊤ s (primitive s f) := by
  refine tsum_congr fun j => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [output_eq hf he t ht]

def derivativeCost :=
  mass (stdOrthonormalBasis ℝ W) (stdOrthonormalBasis ℝ V) B.flip *
    Sharp.IntegratedDerivative.cost

def coeffCost :=
  mass (stdOrthonormalBasis ℝ V) (stdOrthonormalBasis ℝ W) B * multiplierCost

theorem derivative (hs : 0 < s) (d : Massive.EnergySpace.Components s v)
    (e : Massive.EnergySpace.Components s w) :
    let f := term B v e.derivative
    Integrable f (slab s) ∧ Output s f ∧
    realFourier C ⊤ s (primitive s f) ≤ ENNReal.ofReal (derivativeCost B) *
      energy s v * energy s w := by
  intro f
  obtain ⟨u,hu⟩ := (components_iff hs).mpr ⟨d⟩
  obtain ⟨a,ha⟩ := (components_iff hs).mpr ⟨e⟩
  obtain ⟨ho,hb⟩ := real_derivative C (stdOrthonormalBasis ℝ W) (stdOrthonormalBasis ℝ V)
    B.flip a u
  have he : (fun z => B.flip (a.dt z) (u.v z)) =ᵐ[slab s] f := by
    filter_upwards [(e.agrees ha.symm).1,hu] with z h₁ h₂
    exact congrArg₂ (fun x y => B x y) h₂.symm h₁
  refine ⟨integrable B d.mem e.derivative_mem,ho.congr he,?_⟩
  rw [fourier_congr C ho he,Sharp.Euclidean.energy_congr hu,Sharp.Euclidean.energy_congr ha,
    mul_right_comm]
  exact hb

theorem coefficient (hs : 0 < s) (hv : AEStronglyMeasurable v (slab s))
    (hm : M s v < ⊤) (hw : MemLp w 2 (slab s)) :
    let f := term B v w
    LocallyIntegrable f (slab s) ∧ Output s f ∧
      (⨆ t ∈ Icc 0 s, eLpNorm (fun x => primitive s f (t,x)) 2 volume) ≤
        ‖B‖ₑ * Q s v * eLpNorm w 2 (slab s) ∧
      (Xq C .two (restrict s w) < ⊤ →
        realFourier C ⊤ s (primitive s f) ≤
          ENNReal.ofReal (coeffCost B) * M s v * Xq C .two (restrict s w)) := by
  intro f
  letI := FiniteDimensional.complete ℝ V
  have hh : ∃ g, SliceGradient s v g := by
    by_contra hn
    rw [Sharp.Euclidean.M_outside hn] at hm
    exact (lt_irrefl _ hm)
  obtain ⟨g,hg⟩ := hh
  rw [M_eq hg] at hm ⊢
  have hq := le_add_self.trans_lt hm
  obtain ⟨ho,hu⟩ := absolute B hv hw hq
  refine ⟨local_integrable B hv hq hw,ho,hu,?_⟩
  rw [fourier_eq C hw]
  intro hl
  let b := stdOrthonormalBasis ℝ V
  let c := stdOrthonormalBasis ℝ W
  exact (real_multiplier C b c B hs
    (Planar.Euclidean.of_real_sliceGradient b hv hq hg) hw hl).2

end Curvature.Optical.Bootstrap.Integrated
