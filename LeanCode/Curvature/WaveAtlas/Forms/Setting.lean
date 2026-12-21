import Curvature.WaveAtlas.Forms.Norm
import Curvature.Geometry.VectorFields
import Curvature.WaveAtlas.Patch.Basic

/-!
# Wave-slice geometry on an arbitrary open domain

For `st:fd203-3:forms`, the clock gradient and normal use the
same inverse column as the normal flow. Evaluate the signed
second form with the smooth ambient normal. Metric compatibility
removes its derivative from the coordinate formula.
-/

open Filter Module Set Matrix
open scoped ENNReal ContDiff Topology Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Forms
open Weighted (X)
open Sobolev (axis)
open Einstein (metric point spacePart spacetime spatial Sym Mat)
open Einstein.CanonicalData (sliceIn)


structure Setting (L J : ℝ) (O : Set Einstein.X) (G : Einstein.X → Sym 4) : Prop where
  bound : 1 ≤ L
  first : 1 ≤ J
  isOpen : IsOpen O
  smooth : ContDiffOn ℝ ∞ G O
  values : MapsTo G O (Einstein.canonicalSet L)
  derivative : ∀ z ∈ O, ∀ i j k, |(Einstein.jet G z i).val j k| ≤ J

def h (G : Einstein.X → Sym 4) (z : Einstein.X) := pullForm sliceIn (metric G z)

theorem h_apply (G : Einstein.X → Sym 4) (z : Einstein.X) (u v : X) :
    h G z u v = metric G z (sliceIn u) (sliceIn v) := rfl

def normalD (G : Einstein.X → Sym 4) (z : Einstein.X) : X →L[ℝ] Einstein.X :=
  (fderiv ℝ (Einstein.NormalFlow.normal G) z + (Chart.christoffel (metric G) z).flip (Einstein.NormalFlow.normal G z)).comp sliceIn

def k (G : Einstein.X → Sym 4) (z : Einstein.X) : Chart.Form X :=
  -(sliceIn.precomp ℝ).comp ((metric G z).comp (normalD G z))

theorem k_apply (G : Einstein.X → Sym 4) (z : Einstein.X) (u v : X) :
    k G z u v = -metric G z (fderiv ℝ (Einstein.NormalFlow.normal G) z (sliceIn u) +
      Chart.christoffel (metric G) z (sliceIn u) (Einstein.NormalFlow.normal G z)) (sliceIn v) := rfl

theorem h_axis (G : Einstein.X → Sym 4) (z : Einstein.X) (i j : Fin 3) :
    h G z (axis i) (axis j) = spatial (G z).val i j := by
  rw [h_apply,Einstein.CanonicalData.sliceIn_axis,Einstein.CanonicalData.sliceIn_axis,
    Einstein.metric_axis]
  rfl

namespace Setting
variable {L J : ℝ} {O : Set Einstein.X} {G : Einstein.X → Sym 4}
    (P : Setting L J O G) {z : Einstein.X}
include P

theorem positive : 0 < L := zero_lt_one.trans_le P.bound

theorem first_pos : 0 < J := zero_lt_one.trans_le P.first

theorem admissible : MapsTo G O Einstein.admissible :=
  P.values.mono_right (Einstein.canonicalSet_admissible P.positive)

theorem regular : MapsTo G O Einstein.regular := P.admissible.mono_right Einstein.admissible_regular

theorem metric_on : Chart.IsMetricOn (metric G) O :=
  Einstein.isMetricOn P.isOpen P.smooth P.regular

theorem negative (hz : z ∈ O) : (G z).val⁻¹ 0 0 < 0 := (P.admissible hz).2.1

theorem lapse_pos (hz : z ∈ O) : 0 < Einstein.NormalFlow.lapse G z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (P.negative hz)))

theorem lapse_smooth : ContDiffOn ℝ ∞ (Einstein.NormalFlow.lapse G) O :=
  (((Einstein.inverse_entry_smooth 0 0).comp P.smooth P.regular).neg.sqrt
    (fun _ hz => (neg_pos.mpr (P.negative hz)).ne')).inv
      (fun _ hz => (Real.sqrt_pos.mpr (neg_pos.mpr (P.negative hz))).ne')

theorem normal_smooth : ContDiffOn ℝ ∞ (Einstein.NormalFlow.normal G) O := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp_rw [Einstein.NormalFlow.normal_canonical]
  exact (Einstein.CanonicalData.normal_smooth i).comp P.smooth P.admissible

theorem gradient_pair (hz : z ∈ O) (v : Einstein.X) :
    metric G z (Einstein.NormalFlow.gradient G z) v = v 0 := by
  have he : (G z).val *ᵥ (Einstein.NormalFlow.gradient G z).ofLp = (axis 0 : Einstein.X).ofLp := by
    rw [Einstein.NormalFlow.gradient,Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((G z).val.isUnit_iff_isUnit_det.mp (P.regular hz)),
      Matrix.one_mulVec]
  rw [P.metric_on.symm _ hz,Einstein.CanonicalSlab.metric_pair,Einstein.CanonicalData.pairing,he]
  change v.ofLp ⬝ᵥ Pi.single 0 1 = _
  rw [dotProduct_single,mul_one]

theorem normal_pair (hz : z ∈ O) (v : Einstein.X) :
    metric G z (Einstein.NormalFlow.normal G z) v = -Einstein.NormalFlow.lapse G z * v 0 := by
  rw [Einstein.NormalFlow.normal,map_smul,_root_.smul_apply,smul_eq_mul,P.gradient_pair hz]

theorem normal_unit (hz : z ∈ O) : metric G z (Einstein.NormalFlow.normal G z) (Einstein.NormalFlow.normal G z) = -1 := by
  rw [Einstein.NormalFlow.normal_canonical,Einstein.CanonicalSlab.metric_pair]
  exact Einstein.CanonicalData.normal_unit (P.admissible hz)

theorem normal_future (hz : z ∈ O) : metric G z (axis 0) (Einstein.NormalFlow.normal G z) < 0 := by
  rw [Einstein.NormalFlow.normal_canonical,Einstein.CanonicalSlab.metric_pair]
  exact Einstein.CanonicalData.normal_reference (P.admissible hz)

theorem spacelike (hz : z ∈ O) (v : X) (hv : v ≠ 0) : 0 < h G z v v := by
  have hpos := ((Einstein.canonical P.bound).signature (P.values hz)).2.2.2
  have hh := hpos.dotProduct_mulVec_pos (show v.ofLp ≠ 0 from
    fun he => hv (WithLp.ofLp_injective 2 he))
  rw [star_trivial] at hh
  rw [h_apply,Einstein.CanonicalSlab.metric_pair,Einstein.CanonicalData.pairing,
    dotProduct,Fin.sum_univ_succ]
  simp only [Einstein.CanonicalData.sliceIn_apply,Einstein.point_time,Einstein.point_space,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n := 3),zero_mul,mul_zero,zero_add]
  exact hh

def flat (P : Setting L J O G) (hz : z ∈ O) : X ≃ₗ[ℝ] Dual ℝ X :=
  (h G z).toBilinForm.toDual (by
    constructor <;> intro v hv <;> exact by_contra fun hn => (P.spacelike hz v hn).ne' (hv v))

theorem flat_apply (hz : z ∈ O) (u v : X) : P.flat hz u v = h G z u v := rfl

theorem k_eq (hz : z ∈ O) (u v : X) :
    k G z u v = -Einstein.NormalFlow.lapse G z * Chart.christoffel (metric G) z (sliceIn u) (sliceIn v) 0 := by
  have he : (fun y => metric G y (Einstein.NormalFlow.normal G y) (sliceIn v)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [P.isOpen.mem_nhds hz] with y hy
    rw [P.normal_pair hy,Einstein.CanonicalData.sliceIn_apply,Einstein.point_time,mul_zero]
  have hh := P.metric_on.vector_compatible hz (sliceIn u)
    ((P.normal_smooth.contDiffAt (P.isOpen.mem_nhds hz)).differentiableAt (by simp))
    (differentiableAt_const (c := sliceIn v))
  rw [he.fderiv_eq,fderiv_const_apply,_root_.zero_apply,fderiv_const_apply,_root_.zero_apply,
    zero_add,P.normal_pair hz] at hh
  rw [k_apply]
  linarith

end Setting
end Curvature.WaveAtlas.Forms
