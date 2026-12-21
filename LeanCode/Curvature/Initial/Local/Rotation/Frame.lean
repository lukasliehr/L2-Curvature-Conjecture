import Curvature.Initial.Local.Rotation.Charts
import Mathlib.LinearAlgebra.CrossProduct

/-!
# A smooth positive frame on each open hemisphere

Definition 44.4 (`st:initial-local:rotations`). Project the next axis
cyclically, then insert the cross product as the second column.
-/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Local.Rotation
open Angular (Sphere)
open Parabolic.Graph (Ambient)
open RicciCoordinates (Mat)
open Sobolev (axis)

def j (c : Index) : Fin 3 := c.1 + 1

def A (c : Index) (x : Ambient) : Ambient :=
  (√(1 - x (j c)^2))⁻¹ • (axis (j c) - x (j c) • x)

def frame (c : Index) (x : Ambient) : Mat 3 :=
  (![ (A c x).ofLp, x.ofLp ⨯₃ (A c x).ofLp, x.ofLp ] : Mat 3)ᵀ

theorem positive {c : Index} {w : Sphere} (hw : w ∈ patch 0 c) : 0 < 1 - w.val (j c)^2 := by
  have hn : w.val c.1 ≠ 0 := by
    intro he
    have hh : 0 < sign c * w.val c.1 := hw
    rw [he,mul_zero] at hh
    exact lt_irrefl _ hh
  have hj : j c ≠ c.1 := by unfold j; exact (show ∀ i : Fin 3, i + 1 ≠ i by decide) _
  have hb := Finset.single_le_sum (f := fun i => w.val i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),← EuclideanSpace.real_norm_sq_eq,unit] at hb
  nlinarith [sq_pos_of_ne_zero hn]

theorem dot {x y : Ambient} : x.ofLp ⬝ᵥ y.ofLp = ⟪y,x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem first_column {c : Index} {w : Sphere} (hw : w ∈ patch 0 c) :
    w.val.ofLp ⬝ᵥ (A c w.val).ofLp = 0 ∧ (A c w.val).ofLp ⬝ᵥ (A c w.val).ofLp = 1 := by
  have hv : ⟪axis (j c),w.val⟫ = w.val (j c) := by
    simp [axis,EuclideanSpace.inner_single_left]
  have hp := positive hw
  rw [dot,dot,real_inner_self_eq_norm_sq,A,real_inner_smul_left,inner_sub_left,hv,
    real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
  refine ⟨by ring,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,
    inv_pow,Real.sq_sqrt hp.le,norm_sub_sq_real,Sobolev.norm_axis,
    real_inner_smul_right,hv,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
  rw [show (1:ℝ)^2 - 2 * (w.val (j c) * w.val (j c)) + w.val (j c)^2 =
      1 - w.val (j c)^2 by ring,inv_mul_cancel₀ hp.ne']

theorem frame_spec {c : Index} {w : Sphere} (hw : w ∈ patch 0 c) :
    (frame c w.val)ᵀ * frame c w.val = 1 ∧ (frame c w.val).det = 1 ∧
    euclideanOperator (frame c w.val) (axis 2) = w.val := by
  let a := (A c w.val).ofLp
  let b := w.val.ofLp
  let d := b ⨯₃ a
  let M : Mat 3 := ![a,d,b]
  have ha : a ⬝ᵥ a = 1 := (first_column hw).2
  have hb : b ⬝ᵥ b = 1 := by rw [show b = w.val.ofLp from rfl,dot,real_inner_self_eq_norm_sq,unit,one_pow]
  have hx : b ⬝ᵥ a = 0 := (first_column hw).1
  have hy : a ⬝ᵥ b = 0 := (dotProduct_comm _ _).trans hx
  have hd : d ⬝ᵥ d = 1 := by
    unfold d
    rw [cross_dot_cross,hb,ha,hx,zero_mul,one_mul,sub_zero]
  have had : a ⬝ᵥ d = 0 := dot_cross_self _ _
  have hbd : b ⬝ᵥ d = 0 := dot_self_cross _ _
  have hda : d ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans had
  have hdb : d ⬝ᵥ b = 0 := (dotProduct_comm _ _).trans hbd
  change (Mᵀ)ᵀ * Mᵀ = 1 ∧ Mᵀ.det = 1 ∧ euclideanOperator Mᵀ (axis 2) = w.val
  rw [transpose_transpose,det_transpose]
  refine ⟨?_,?_,?_⟩
  · ext i k
    change M i ⬝ᵥ M k = _
    fin_cases i <;> fin_cases k <;> simp [M,ha,hb,hx,hy,hd,had,hbd,hda,hdb]
  · rw [show M = ![a,d,b] from rfl,← triple_product_eq_det,triple_product_permutation]
    exact hd
  · apply PiLp.ext
    intro i
    change (Mᵀ *ᵥ (axis (2:Fin 3)).ofLp) i = _
    simp [Matrix.mulVec,dotProduct,axis,M,b]

theorem cross_formula (x y : Fin 3 → ℝ) (i : Fin 3) :
    (x ⨯₃ y) i = x (i+1) * y (i+2) - x (i+2) * y (i+1) := by
  fin_cases i <;> rfl

theorem frame_smooth {c : Index} {x : Ambient} (hx : 0 < 1 - x (j c)^2)
    (i k : Fin 3) : ContDiffAt ℝ ∞ (fun z => frame c z i k) x := by
  have hc (l : Fin 3) : ContDiffAt ℝ ∞ (fun z : Ambient => z l) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt
  have hA : ContDiffAt ℝ ∞ (A c) x :=
    (((contDiffAt_const.sub ((hc _).pow 2)).sqrt hx.ne').inv (Real.sqrt_pos.mpr hx).ne').smul
      (contDiffAt_const.sub ((hc _).smul contDiffAt_id))
  have ha (l : Fin 3) : ContDiffAt ℝ ∞ (fun z : Ambient => A c z l) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt.comp x hA
  fin_cases k
  · exact ha i
  · change ContDiffAt ℝ ∞ (fun z : Ambient => (z.ofLp ⨯₃ (A c z).ofLp) i) x
    simp only [cross_formula]
    exact ((hc _).mul (ha _)).sub ((hc _).mul (ha _))
  · exact hc i

end Curvature.Initial.Local.Rotation
