import Curvature.Wave.ReductionCoefficients
import Curvature.Geometry.ObserverComparison.Vectors

/-!
# The wave metric at one point

For Definition 18.12 (`st:wave:geometric-setting`), use the full coordinate
space at a face. Its dimension is independent of the location in the chart.
The spatial dimension is arbitrary. A reflection in the observer's rest space
specifies any one spatial basis vector.
-/

open Matrix Module Set
open scoped Matrix Real
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d m : ℕ}

abbrev pair (G : Mat m) : LinearMap.BilinForm ℝ (Vec m) := Matrix.toLinearMap₂' ℝ G

theorem pair_apply (G : Mat m) (x y : Vec m) : pair G x y = x ⬝ᵥ G *ᵥ y :=
  Matrix.toLinearMap₂'_apply' _ _ _

theorem pair_swap {G : Mat m} (hs : G.IsSymm) (x y : Vec m) :
    pair G x y = pair G y x := by
  rw [pair_apply,pair_apply,← dotProduct_transpose_mulVec,hs.eq]

def lower (G : Mat m) (x : Vec m) := G *ᵥ x

def raise (G : Mat m) (ξ : Vec m) := G⁻¹ *ᵥ ξ

variable {G : Mat (d+1)} {X Y : Vec (d+1)}

theorem Lorentz.left (h : Lorentz G) : G⁻¹ * G = 1 :=
  G.nonsing_inv_mul (G.isUnit_iff_isUnit_det.mp h.unit)

theorem Lorentz.right (h : Lorentz G) : G * G⁻¹ = 1 :=
  G.mul_nonsing_inv (G.isUnit_iff_isUnit_det.mp h.unit)

theorem lower_raise (h : Lorentz G) (ξ : Vec (d+1)) :
    lower G (raise G ξ) = ξ := by
  rw [lower,raise,mulVec_mulVec,h.right,one_mulVec]

theorem raise_lower (h : Lorentz G) (x : Vec (d+1)) :
    raise G (lower G x) = x := by
  rw [lower,raise,mulVec_mulVec,h.left,one_mulVec]

theorem pair_raise (h : Lorentz G) (ξ x : Vec (d+1)) :
    pair G (raise G ξ) x = ξ ⬝ᵥ x := by
  rw [pair_swap h.symm,pair_apply,dotProduct_comm]
  exact congrArg (· ⬝ᵥ x) (lower_raise h ξ)

/-- Coordinate time covector, with the time index first. -/
def clock (d : ℕ) : Vec (d+1) := Pi.single 0 1

def normal (G : Mat (d+1)) := (-n G) • raise G (clock d)

theorem normal_apply (G : Mat (d+1)) (i : Fin (d+1)) :
    normal G i = -n G * G⁻¹ i 0 := by
  simp [normal,raise,clock]

theorem pair_normal (h : Lorentz G) (V : Vec (d+1)) :
    pair G V (normal G) = -n G * V 0 := by
  rw [pair_swap h.symm,normal,map_smul,LinearMap.smul_apply,smul_eq_mul,pair_raise h]
  simp [clock]

theorem normal_unit (h : Lorentz G) (hS : Spacelike G) :
    pair G (normal G) (normal G) = -1 := by
  rw [pair_normal h,normal_apply,inverse_time h hS]
  have hn := (lapse_pos h hS).ne'
  field_simp

def Future (G : Mat (d+1)) (V : Vec (d+1)) : Prop :=
  pair G V V ≤ 0 ∧ pair G V (normal G) < 0

theorem future_iff (h : Lorentz G) (hS : Spacelike G) (V : Vec (d+1)) :
    Future G V ↔ pair G V V ≤ 0 ∧ 0 < V 0 := by
  rw [Future,pair_normal h,neg_mul,neg_lt_zero,mul_pos_iff_of_pos_left (lapse_pos h hS)]

theorem future_normal (h : Lorentz G) (hS : Spacelike G) : Future G (normal G) := by
  have hn := (normal_unit h hS).trans_lt neg_one_lt_zero
  exact ⟨hn.le,hn⟩

theorem Future.ne_zero (h : Future G X) : X ≠ 0 := by
  rintro rfl
  simpa using h.2

theorem normal_orthogonal (h : Lorentz G) (hS : Spacelike G) (V : Vec (d+1)) :
    pair G V (normal G) = 0 ↔ V 0 = 0 := by
  simp [pair_normal h,(lapse_pos h hS).ne']

theorem normal_spatial (h : Lorentz G) (hS : Spacelike G) {V W : Vec (d+1)}
    (hv : V 0 = 0) (hw : W 0 = 0) :
    pair G V W = pair (spatial G) (Fin.tail V) (Fin.tail W) := by
  simp [pair_apply,metric_split h hS,hv,hw]

abbrev Frame (G : Mat (d+1)) (b : Basis (Fin (d+1)) ℝ (Vec (d+1))) :=
  Observer.LorentzFrame (pair G) b 0

theorem Lorentz.frame (h : Lorentz G) :
    ∃ b : Basis (Fin (d+1)) ℝ (Vec (d+1)), Frame G b := by
  have hn : (pair G).Nondegenerate :=
    Matrix.nondegenerate_toLinearMap₂'_iff.mpr (Matrix.nondegenerate_iff_det_ne_zero.mpr h.det_neg.ne)
  obtain ⟨b,t,hb⟩ := exists_lorentz_frame (pair_swap h.symm) hn h.index
    (by simp [Vec] : finrank ℝ (Vec (d+1)) = d+1)
  let e := Equiv.swap t 0
  have he : e t = 0 := Equiv.swap_apply_left ..
  refine ⟨b.reindex e,fun i j => ?_⟩
  rw [Basis.reindex_apply,Basis.reindex_apply,hb]
  simp only [Equiv.apply_eq_iff_eq,Equiv.symm_apply_eq,he]

theorem adapted (h : Lorentz G) (hX : pair G X X = -1) :
    ∃ b : Basis (Fin (d+1)) ℝ (Vec (d+1)), b 0 = X ∧ Frame G b := by
  obtain ⟨_,hb⟩ := h.frame
  exact hb.adapt (pair_swap h.symm) hX

theorem orthogonal_positive (h : Lorentz G) (hX : pair G X X = -1)
    (hy : Y ≠ 0) (ho : pair G Y X = 0) : 0 < pair G Y Y := by
  obtain ⟨b,rfl,hb⟩ := adapted h hX
  simpa only [Observer.form_apply,ho,mul_zero,add_zero] using hb.ortho.pos hy

/-- This includes the case in which the chosen spatial direction is the
only spatial basis vector. -/
theorem adapted_normal (h : Lorentz G) (hX : pair G X X = -1)
    (hy : pair G Y Y = 1) (ho : pair G X Y = 0) (i : Fin d) :
    ∃ b : Basis (Fin (d+1)) ℝ (Vec (d+1)), b 0 = X ∧ b i.succ = Y ∧ Frame G b := by
  obtain ⟨b,rfl,hb⟩ := adapted h hX
  by_cases he : b i.succ = Y
  · exact ⟨b,rfl,he,hb⟩
  let w := b i.succ - Y
  have hs := pair_swap h.symm
  have hw : pair G w (b 0) = 0 := by rw [hs]; simp [w,hb 0 i.succ,ho,(Fin.succ_ne_zero i).symm]
  have hw' : pair G w w ≠ 0 :=
    (orthogonal_positive h hX (sub_ne_zero.mpr he) hw).ne'
  have ha : pair G w w = 2 * pair G w (b i.succ) := by
    rw [show w = b i.succ - Y from rfl,map_sub (pair G (b i.succ - Y)),
      hs (b i.succ - Y) (b i.succ),hs (b i.succ - Y) Y,map_sub,map_sub,hy,hs Y (b i.succ)]
    simp [hb i.succ i.succ]
    ring
  let P := LinearEquiv.ofInvolutive (Observer.reflect (pair G) w)
    (Observer.reflect_involutive hw')
  refine ⟨b.map P,?_,?_,fun j k => (Observer.reflect_isometry hs hw' (b j) (b k)).trans (hb j k)⟩
  · change Observer.reflect (pair G) w (b 0) = b 0
    rw [Observer.reflect_apply,hw,mul_zero,zero_smul,sub_zero]
  · change Observer.reflect (pair G) w (b i.succ) = Y
    rw [Observer.reflect_apply,div_mul_eq_mul_div,← ha,div_self hw',one_smul]
    exact sub_sub_cancel _ _

end Curvature.Wave.CoordinateMetric
