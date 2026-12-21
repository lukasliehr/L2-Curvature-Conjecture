import Curvature.Einstein.CanonicalSlab.Constraints.Slice
import Curvature.Einstein.Spacetime

/-!
# Normal time field in a wave chart

Part (1) of `st:einstein-c:flow`. We write L for the coefficient
bound, equal to 2Λ in the lemma. Use the actual first column of
the inverse and the future test against the coordinate time vector.
-/

open Filter Module Set Metric Matrix
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology Real
noncomputable section

namespace Curvature.Einstein.NormalFlow
open Sobolev (axis)
open CanonicalSlab (metric_pair)

abbrev Base := ℝ × SpatialVector

def box (T : ℝ) (U : Set SpatialVector) : Set Base := Ioo (-T) T ×ˢ U

def slab (T : ℝ) (U : Set SpatialVector) : Set X := spacetime.symm ⁻¹' box T U

@[simp] theorem point_mem {T t : ℝ} {U : Set SpatialVector} {x : SpatialVector} :
    point t x ∈ slab T U ↔ t ∈ Ioo (-T) T ∧ x ∈ U := by simp [slab,box]

@[simp] theorem spacetime_mem {T : ℝ} {U : Set SpatialVector} {p : Base} :
    spacetime p ∈ slab T U ↔ p ∈ box T U := by simp [slab]

@[simp] theorem slab_univ (T : ℝ) : slab T univ = Iteration.openSlab T := by
  ext z
  simp [slab,box,Iteration.openSlab]

structure Setting (L T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) : Prop where
  bound : 1 ≤ L
  width : 0 < T
  openSet : IsOpen U
  smooth : ContDiffOn ℝ ∞ g (slab T U)
  values : MapsTo g (slab T U) (canonicalSet L)

def gradient (g : X → Sym 4) (z : X) : X :=
  Matrix.toLpLin 2 2 (g z).val⁻¹ (axis 0)

def lapse (g : X → Sym 4) (z : X) := (√(-(g z).val⁻¹ 0 0))⁻¹

def normal (g : X → Sym 4) (z : X) : X := -lapse g z • gradient g z

def V (g : X → Sym 4) (z : X) : X := ((g z).val⁻¹ 0 0)⁻¹ • gradient g z

def W (g : X → Sym 4) (p : Base) : SpatialVector := spacePart (V g (spacetime p))

theorem gradient_entry (g : X → Sym 4) (z : X) (i : Fin 4) :
    gradient g z i = (g z).val⁻¹ i 0 := by
  change ((g z).val⁻¹ *ᵥ Pi.single 0 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem V_entry (g : X → Sym 4) (z : X) (i : Fin 4) :
    V g z i = (g z).val⁻¹ i 0 / (g z).val⁻¹ 0 0 := by
  rw [V,PiLp.smul_apply,smul_eq_mul,gradient_entry,div_eq_inv_mul]

theorem W_entry (g : X → Sym 4) (p : Base) (i : Fin 3) :
    W g p i = (g (spacetime p)).val⁻¹ i.succ 0 / (g (spacetime p)).val⁻¹ 0 0 :=
  V_entry _ _ _

theorem normal_canonical (g : X → Sym 4) (z : X) :
    normal g z = WithLp.toLp 2 (CanonicalData.normal (g z)) := by
  ext i
  rw [normal,PiLp.smul_apply,smul_eq_mul,gradient_entry,(symm _).inv.apply 0 i]
  rfl

theorem spacePart_le (v : X) : ‖spacePart v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (sq_nonneg _)

namespace Setting

variable {L T δ : ℝ} {U : Set SpatialVector} {g : X → Sym 4}
    (P : Setting L T U g)

variable {z : X} {p : Base}
include P

theorem positive : 0 < L := zero_lt_one.trans_le P.bound

theorem open_box : IsOpen (box T U) := isOpen_Ioo.prod P.openSet

theorem open_slab : IsOpen (slab T U) := P.open_box.preimage spacetime.symm.continuous

theorem regular : MapsTo g (slab T U) Einstein.regular :=
  fun _ hz => (P.values hz).1

theorem metric_on : Chart.IsMetricOn (metric g) (slab T U) :=
  Einstein.isMetricOn P.open_slab P.smooth P.regular

theorem negative (hz : z ∈ slab T U) : (g z).val⁻¹ 0 0 < 0 :=
  (canonicalSet_admissible P.positive (P.values hz)).2.1

theorem gradient_pair (hz : z ∈ slab T U) (v : X) : metric g z (gradient g z) v = v 0 := by
  have he : (g z).val *ᵥ (gradient g z).ofLp = (axis 0 : X).ofLp := by
    rw [gradient,Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((g z).val.isUnit_iff_isUnit_det.mp (P.regular hz)),
      Matrix.one_mulVec]
  rw [P.metric_on.symm _ hz,metric_pair,CanonicalData.pairing,he]
  change v.ofLp ⬝ᵥ Pi.single 0 1 = _
  rw [dotProduct_single,mul_one]

theorem gradient_eq (hz : z ∈ slab T U) :
    gradient g z = (metric g z).inverse (fderiv ℝ (fun y : X => y 0) z) := by
  apply (P.metric_on.invertible _ hz).injective
  change metric g z (gradient g z) = metric g z ((metric g z).inverse
    (fderiv ℝ (EuclideanSpace.proj 0 : X →L[ℝ] ℝ) z))
  rw [(P.metric_on.invertible _ hz).self_apply_inverse,ContinuousLinearMap.fderiv]
  exact ContinuousLinearMap.ext (P.gradient_pair hz)

theorem gradient_past (hz : z ∈ slab T U) :
    metric g z (gradient g z) (gradient g z) < 0 ∧
      0 < metric g z (gradient g z) (axis 0) := by
  rw [P.gradient_pair hz,P.gradient_pair hz,gradient_entry]
  exact ⟨P.negative hz,by simp [axis]⟩

theorem lapse_pos (hz : z ∈ slab T U) : 0 < lapse g z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (P.negative hz)))

theorem normal_unit (hz : z ∈ slab T U) : metric g z (normal g z) (normal g z) = -1 := by
  rw [normal_canonical,metric_pair]
  exact CanonicalData.normal_unit (canonicalSet_admissible P.positive (P.values hz))

theorem normal_future (hz : z ∈ slab T U) : metric g z (axis 0) (normal g z) < 0 := by
  rw [normal_canonical,metric_pair]
  exact CanonicalData.normal_reference (canonicalSet_admissible P.positive (P.values hz))

theorem normal_pair (hz : z ∈ slab T U) (v : X) :
    metric g z (normal g z) v = -lapse g z * v 0 := by
  rw [normal,map_smul,_root_.smul_apply,smul_eq_mul,P.gradient_pair hz]

theorem normal_orthogonal (hz : z ∈ slab T U) (v : SpatialVector) :
    metric g z (normal g z) (point 0 v) = 0 := by rw [P.normal_pair hz,point_time,mul_zero]

theorem V_eq (hz : z ∈ slab T U) : V g z = lapse g z • normal g z := by
  rw [V,normal,smul_smul,mul_neg,← sq,lapse,inv_pow,
    Real.sq_sqrt (neg_pos.mpr (P.negative hz)).le,inv_neg,neg_neg]

theorem V_time (hz : z ∈ slab T U) : V g z 0 = 1 := by
  rw [V_entry,div_self (P.negative hz).ne]

theorem V_decomposition (hp : p ∈ box T U) : point 1 (W g p) = V g (spacetime p) := by
  rw [← P.V_time (spacetime_mem.mpr hp),W,point_spacePart]

theorem speed (hz : z ∈ slab T U) : ‖V g z‖ ≤ L ^ 2 := by
  have hi : ‖((g z).val⁻¹ 0 0)⁻¹‖ ≤ L := by
    rw [norm_inv,Real.norm_eq_abs,abs_of_neg (P.negative hz)]
    exact (inv_le_comm₀ (neg_pos.mpr (P.negative hz)) P.positive).mpr
      (le_neg.mpr (P.values hz).2.2.2.1)
  have he : ‖gradient g z‖ ≤ L := (((g z).val⁻¹).l2_opNorm_mulVec (axis 0)).trans
    (by simpa using (P.values hz).2.2.1)
  rw [V,norm_smul,sq]
  exact mul_le_mul hi he (norm_nonneg _) P.positive.le

theorem W_speed (hp : p ∈ box T U) : ‖W g p‖ ≤ L ^ 2 :=
  (spacePart_le _).trans (P.speed (spacetime_mem.mpr hp))

theorem smooth_W : ContDiffOn ℝ ∞ (W g) (box T U) := by
  have hs : ContDiffOn ℝ ∞ (g ∘ spacetime) (box T U) :=
    P.smooth.comp spacetime.contDiff.contDiffOn fun _ hp => spacetime_mem.mpr hp
  have hm : MapsTo (g ∘ spacetime) (box T U) Einstein.regular :=
    fun _ hp => P.regular (spacetime_mem.mpr hp)
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp_rw [W_entry]
  exact ((inverse_entry_smooth i.succ 0).comp hs hm).div
    ((inverse_entry_smooth 0 0).comp hs hm) fun _ hp => (P.negative (spacetime_mem.mpr hp)).ne

end Setting
end Curvature.Einstein.NormalFlow
