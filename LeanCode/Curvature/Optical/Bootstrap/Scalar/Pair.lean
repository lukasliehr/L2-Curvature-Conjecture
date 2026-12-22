import Curvature.Optical.Bootstrap.GraphPair
import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Bootstrap.Resolvent.Comparison

/-!
# Component and intrinsic energies of the real scalar potential

Step 2 of `st:fd112-2:scalar`. Use the given Sobolev paths as the
spatial sections of the Borel data. Their physical traces agree at
every time, and the half-order cap is the prescribed one. The error
is estimated in the bulk Fourier sum using its own half-order path.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff slab time)
open Sharp.Euclidean (energy)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Planar.Bands (extend extend_mem extend_norm)
open GraphPair (BulkVersion five scalarDatum extend_memLp)
open Resolvent (mixed pairEnergy)
open Massive.Slice (half)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B : ℝ} {A : SmallFace C p K₀ h η s}
    {W : Time s → Hs.realSpace 1 2 X} {D : Time s → L2Class 2 X}
    {w₀ : Hs.realSpace (1/2) 2 X} {E : Time s → Hs.realSpace (1/2) 2 X}
    {w d e : PlaneEvent → X} (H : GraphPair.Solution A B W D w₀ E w d e)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

private theorem physical_slices {a : ℝ} (ha : 0 ≤ a) {V : Time s → Hs.realSpace a 2 X}
    {v : PlaneEvent → X} (hv : BulkVersion (fun t => Hs.realPhysical ha (V t)) v) :
    ∀ᵐ t ∂time s, ⇑(Hs.realPhysical ha (extend V t)) =ᵐ[volume] fun x => v (t,x) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [show extend V t = V ⟨t,ht⟩ from extend_mem V ⟨t,ht⟩]
  exact hv.slices ⟨t,ht⟩

def pairComponents : Massive.EnergySpace.Components s w where
  section₁ := extend W
  derivative := d
  trace := extend (fun t => Hs.realPhysical zero_le_one (W t))
  cap := w₀
  mem := H.value.mem
  spatial := ⟨extend_memLp H.continuous,physical_slices zero_le_one H.value⟩
  derivative_mem := H.rate.mem
  weak := H.weak.weak
  value := H.value.value
  initial := H.cap.trans (extend_mem (fun t => Hs.realPhysical zero_le_one (W t))
    ⟨0,left_mem_Icc.mpr A.duration.le⟩).symm

def pairCost (K₀ B : ℝ) :=
  max 1 ((2 + Resolvent.energyCost K₀ * 2 + Massive.Arrays.bulkCost (1/2) + 1) * |B|)

theorem pairCost_one (K₀ B : ℝ) : 1 ≤ pairCost K₀ B := le_max_left _ _

private theorem sum_bound {x y z a b : ℝ≥0∞} (hη : 0 ≤ η)
    (hx : x ≤ 2 * a) (hy : y ≤ ENNReal.ofReal (Resolvent.energyCost K₀) * x)
    (hz : z ≤ ENNReal.ofReal (Massive.Arrays.bulkCost (1/2)) * b) (hb : b ≤ a)
    (ha : a ≤ ENNReal.ofReal (B*η)) :
    x + y + z + b ≤ ENNReal.ofReal (pairCost K₀ B * η) := by
  have hk := zero_le_one.trans (Resolvent.energyCost_one K₀)
  have hc := zero_le_one.trans (Massive.Arrays.one_le_bulkCost half.1)
  have h := add_le_add (add_le_add (add_le_add hx
    (hy.trans (mul_le_mul_right hx _))) (hz.trans (mul_le_mul_right hb _))) hb
  refine h.trans ?_
  let k := 2 + Resolvent.energyCost K₀ * 2 + Massive.Arrays.bulkCost (1/2) + 1
  have hn : 0 ≤ k := by unfold k; positivity
  have he : 2 * a + ENNReal.ofReal (Resolvent.energyCost K₀) * (2*a) +
      ENNReal.ofReal (Massive.Arrays.bulkCost (1/2)) * a + a = ENNReal.ofReal k * a := by
    unfold k
    rw [ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_add (by positivity) hc,ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_mul hk,ENNReal.ofReal_ofNat,ENNReal.ofReal_one,add_mul,add_mul,add_mul,
      one_mul,mul_assoc]
  rw [he]
  refine (mul_le_mul_right ha _).trans ?_
  rw [← ENNReal.ofReal_mul hn,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self B) hn).trans (le_max_right _ _)) hη)

include H

theorem pair_weak : Hodge.WeakTime s w (scalarDatum A - e) := by
  refine Sobolev.HasWeakDeriv.congr H.weak.weak EventuallyEq.rfl ?_
  filter_upwards [(Sobolev.weakDeriv_nil_iff.mp H.weak.equation).2] with z hz
  exact eq_sub_iff_add_eq.mpr hz

theorem pair_components_bound : (pairComponents H).size ≤ five W D w₀ E := by
  change eLpNorm (extend W) 2 (time s) + eLpNorm d 2 (slab s) + ‖w₀‖ₑ ≤ _
  rw [extend_norm,H.rate.norm_eq,five]
  exact le_trans le_self_add le_self_add

theorem pair_mixed_path :
    mixed C s e ≤ ENNReal.ofReal (Massive.Arrays.bulkCost (1/2)) * eLpNorm E 2 (intervalMeasure s) := by
  have he := (Massive.EnergyProduct.spatial_bulk C half.1 H.correction.mem.1
    (extend_memLp H.error) (physical_slices half.1.le H.correction)).2.2
  rw [extend_norm] at he
  exact he

theorem pair_bound :
    energy s w + pairEnergy A w + mixed C s e + eLpNorm E 2 (intervalMeasure s) ≤
      ENNReal.ofReal (pairCost K₀ B * η) :=
  sum_bound A.positive.le (((pairComponents H).energy_bounds A.duration).2.trans
    (mul_le_mul_right (pair_components_bound H) _)) (Resolvent.pair_comparison A w).2
    (pair_mixed_path H) le_add_self H.bound

theorem pair_energy : energy s w ≤ ENNReal.ofReal (pairCost K₀ B * η) :=
  le_self_add.trans (le_self_add.trans (le_self_add.trans (pair_bound H)))

theorem pair_intrinsic : pairEnergy A w + mixed C s e ≤ ENNReal.ofReal (pairCost K₀ B * η) :=
  (add_le_add le_add_self le_rfl).trans (le_self_add.trans (pair_bound H))

theorem pair_mixed : mixed C s e ≤ ENNReal.ofReal (pairCost K₀ B * η) :=
  le_add_self.trans (pair_intrinsic H)

end Curvature.Optical.Bootstrap.Scalar
