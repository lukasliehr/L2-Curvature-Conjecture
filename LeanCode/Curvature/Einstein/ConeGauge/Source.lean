import Curvature.Einstein.Ricci.Within
import Curvature.Einstein.GaugeWave

/-!
# The gauge wave as a homogeneous linear equation

For `st:a3-end-wave:cones` (1), build the lower-order operator on the
value and the four ordinary first partials of a column. Its coefficients
use only the inverse metric, connection, first connection derivatives
and Ricci tensor. The two first-order connection terms are kept separate.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)

def gaugeColumn (D : Set X) (g : X → Sym 4) (x : X) : X :=
  WithLp.toLp 2 fun i => CWithin D g i x

@[simp] theorem gaugeColumn_apply (D : Set X) (g : X → Sym 4) (x : X) (i : Fin 4) :
    gaugeColumn D g x i = CWithin D g i x := rfl

variable {D : Set X} {g : X → Sym 4} {x : X}
    (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)

include hu hg hd in
theorem gaugeColumn_smooth : ContDiffOn ℝ ∞ (gaugeColumn D g) D :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr (CWithin_smooth hu hg hd))

namespace ConeGauge

abbrev Data := X × (Fin 4 → X)

def value (i : Fin 4) : Data →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ X _)

def first (b i : Fin 4) : Data →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp ((ContinuousLinearMap.proj b).comp
    (ContinuousLinearMap.snd ℝ X (Fin 4 → X)))

/-- The covariant first partial on arbitrary value and gradient data. -/
def covariant (D : Set X) (g : X → Sym 4) (x : X) (b ν : Fin 4) : Data →L[ℝ] ℝ :=
  first b ν - ∑ i, ΓWithin D g i b ν x • value i

/-- Ordinary second partial minus the covariant second partial. -/
def remainder (D : Set X) (g : X → Sym 4) (x : X) (a b ν : Fin 4) : Data →L[ℝ] ℝ :=
  (∑ i, (fderivWithin ℝ (ΓWithin D g i b ν) D x (axis a) • value i +
    ΓWithin D g i b ν x • first a i)) +
  (∑ i, ΓWithin D g i a b x • covariant D g x i ν) +
  ∑ i, ΓWithin D g i a ν x • covariant D g x b i

def row (D : Set X) (g : X → Sym 4) (x : X) (ν : Fin 4) : Data →L[ℝ] ℝ :=
  (∑ a, ∑ b, (g x).val⁻¹ a b • remainder D g x a b ν) -
  (∑ i, ∑ j, (ricciWithin D g x ν i * (g x).val⁻¹ i j) • value j)

def source (D : Set X) (g : X → Sym 4) (x : X) : Data →L[ℝ] X :=
  ∑ ν, (ContinuousLinearMap.toSpanSingleton ℝ (axis ν)).comp (row D g x ν)

theorem source_apply (D : Set X) (g : X → Sym 4) (x : X) (w : Data) (ν : Fin 4) :
    source D g x w ν = row D g x ν w := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj ν
  change L (source D g x w) = _
  rw [source,sum_apply,map_sum]
  simp [L,axis,mul_ite]

include hu hg hd

theorem covariant_smooth (b ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => covariant D g x b ν) D :=
  contDiffOn_const.sub (ContDiffOn.sum fun i _ =>
    (ΓWithin_smooth hu hg hd i b ν).smul contDiffOn_const)

theorem remainder_smooth (a b ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => remainder D g x a b ν) D := by
  unfold remainder
  exact ((ContDiffOn.sum fun i _ =>
    ((ΓWithin_partial_smooth hu hg hd i b ν a).smul contDiffOn_const).add
      ((ΓWithin_smooth hu hg hd i b ν).smul contDiffOn_const)).add
        (ContDiffOn.sum fun i _ =>
          (ΓWithin_smooth hu hg hd i a b).smul (covariant_smooth hu hg hd i ν))).add
      (ContDiffOn.sum fun i _ =>
        (ΓWithin_smooth hu hg hd i a ν).smul (covariant_smooth hu hg hd b i))

theorem row_smooth (ν : Fin 4) : ContDiffOn ℝ ∞ (fun x => row D g x ν) D := by
  unfold row
  exact (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (inverse_entry hg hd a b).smul (remainder_smooth hu hg hd a b ν)).sub
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((ricciWithin_smooth hu hg hd ν i).mul (inverse_entry hg hd i j)).smul contDiffOn_const)

theorem source_smooth : ContDiffOn ℝ ∞ (source D g) D :=
  ContDiffOn.sum fun ν _ => contDiffOn_const.clm_comp (row_smooth hu hg hd ν)

end ConeGauge
end Curvature.Einstein
