import Curvature.Exterior.ScaledPhase
import Curvature.Einstein.ConstraintFields
import Curvature.Geometry.NormalWave
import Curvature.Initial.ConnectionTrace.Metric
import Curvature.Optical.Slab

/-!
# Physical coordinates and wave coefficient

Lemma 70.33 (`st:fd094-2:wave-formula`). The spacetime metric is the
normal product on the open time interval. The second form on the closed
interval uses the one-sided derivative of the spatial metric. The scalar
wave at a cap is the limit of the interior scalar Laplacian. Existence
of this limit is proved in the wave formula.
-/

open Filter Set
open scoped ContDiff Topology Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space)
open Einstein (Mat)
open Optical.NormalData (Event momentum)
open RicciCoordinates (Γ form)
open Sobolev (axis)

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S)

def inside (S : ℝ) : Set Event := Ioo 0 S ×ˢ univ

def spatial (t : ℝ) (x : Space) := d.g (t,x)

def k (t : ℝ) (x : Space) : Mat 3 :=
  -(2 * d.n (t,x))⁻¹ • derivWithin (fun v => d.g (v,x)) (Icc 0 S) t

def Maximal : Prop :=
  ∀ t ∈ Ioo 0 S, ∀ x, Einstein.ConstraintFields.trace (spatial d t) (k d t) x = 0

def b (t : ℝ) (x : Space) (w : Sphere) :=
  Star.β (d.g (t,x))⁻¹ (momentum d.u t x w)

def N (t : ℝ) (x : Space) (w : Sphere) :=
  Star.N (d.g (t,x))⁻¹ (momentum d.u t x w)

def divergence (t : ℝ) (x : Space) (w : Sphere) :=
  (∑ i : Fin 3, fderiv ℝ (fun y => N d t y w) x (axis i) i) +
    ∑ i, ∑ j, Γ (spatial d t) i i j x * N d t x w j

def phase (w : Sphere) (z : Event) := d.u (z.1,z.2,w)
def leaf (z : Event) := form (d.g z)

def metric (z : Event) : Chart.Form Event :=
  let L := ContinuousLinearMap.fst ℝ ℝ Space
  let P := ContinuousLinearMap.snd ℝ ℝ Space
  (-(d.n z)^2) • (L.smulRight L) + (P.precomp ℝ).comp ((leaf d z).comp P)

theorem metric_apply (z u v : Event) :
    metric d z u v = -(d.n z)^2 * u.1 * v.1 + leaf d z u.2 v.2 := by
  rw [mul_assoc]
  rfl

def wave (t : ℝ) (x : Space) (w : Sphere) :=
  limUnder (𝓝[Ioo 0 S] t) (fun v => Chart.scalarLaplace (metric d) (phase d w) (v,x))

theorem positive (ht : t ∈ Icc 0 S) (x : Space) : (d.g (t,x)).PosDef :=
  PhaseInverse.positive (d.symmetric t ht x) (d.metric t ht x) d.ellipticity

theorem lapse_pos (ht : t ∈ Icc 0 S) (x : Space) : 0 < d.n (t,x) :=
  lt_of_lt_of_le (by norm_num) (d.lapse t ht x).1

theorem b_pos (ht : t ∈ Icc 0 S) (x : Space) (w : Sphere) : 0 < b d t x w :=
  Star.β_pos (positive d ht x).inv (d.nonzero t ht x w)

theorem normal_unit (ht : t ∈ Icc 0 S) (x : Space) (w : Sphere) :
    leaf d (t,x) (N d t x w) (N d t x w) = 1 := by
  rw [leaf,Parabolic.Graph.form_inner]
  exact Star.unit (positive d ht x) (d.nonzero t ht x w)

theorem inside_open (S : ℝ) : IsOpen (inside S) := isOpen_Ioo.prod isOpen_univ

theorem inside_subset (S : ℝ) : inside S ⊆ Optical.Slab.side (Icc 0 S) Space :=
  prod_mono Ioo_subset_Icc_self Subset.rfl

theorem metric₂ (ht : t ∈ Icc 0 S) :
    RicciCoordinates.Metric₂ (spatial d t) univ :=
  ⟨isOpen_univ,((d.smooth_g.spatial ht).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
    fun x _ => d.symmetric _ ht x,fun x _ => (positive d ht x).det_pos.ne'⟩

end Curvature.Exterior.WaveFormula
