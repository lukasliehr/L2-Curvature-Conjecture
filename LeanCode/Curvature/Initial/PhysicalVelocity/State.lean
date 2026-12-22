import Curvature.Initial.PhysicalVelocity.Weight

/-!
# Rationalized speed difference

For `st:physical-metric:word-transfer:estimate`, include the
normalized inverse metric difference as an additional variable.
Rationalization gives a smooth function of these variables
multiplied by the original small size. This identity remains
valid at size zero, because then the inverses agree.
-/

open Filter MeasureTheory Set Metric
open scoped Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field form_sub form_one)
open RicciCoordinates (Mat form coord)
open Inversion (Seed Sign G q c)

abbrev Matrices := Mat 3 × Mat 3 × Mat 3
abbrev State := Matrices × Space

def first (s : State) := form s.1.1 s.2 s.2
def second (s : State) := form s.1.2.1 s.2 s.2
def numerator (s : State) := form s.1.2.2 s.2 s.2
def valid (s : State) := 0 < first s ∧ 0 < second s
def coeff (s : State) := numerator s / (√(first s) + √(second s))
def domain (B : ℝ) :=
  closedBall (0:State) B ∩ {s | 1/8 ≤ first s} ∩ {s | 1/8 ≤ second s}

theorem quad_smooth {Y : State → Mat 3} (h : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun z => form (Y z) z.2 z.2) := by
  simp only [RicciCoordinates.form_apply]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((coord i j).contDiff.comp h).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd))

theorem first_smooth : ContDiff ℝ ∞ first := quad_smooth contDiff_fst.fst
theorem second_smooth : ContDiff ℝ ∞ second := quad_smooth contDiff_fst.snd.fst
theorem numerator_smooth : ContDiff ℝ ∞ numerator := quad_smooth contDiff_fst.snd.snd

theorem domain_compact (B : ℝ) : IsCompact (domain B) :=
  ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const first_smooth.continuous)).inter_right
      (isClosed_le continuous_const second_smooth.continuous)

theorem domain_valid {B : ℝ} {s : State} (h : s ∈ domain B) : valid s :=
  ⟨lt_of_lt_of_le (by norm_num) h.1.2,lt_of_lt_of_le (by norm_num) h.2⟩

theorem coeff_smooth {s : State} (h : valid s) : ContDiffAt ℝ ∞ coeff s :=
  numerator_smooth.contDiffAt.div ((first_smooth.contDiffAt.sqrt h.1.ne').add
    (second_smooth.contDiffAt.sqrt h.2.ne'))
    (add_pos (Real.sqrt_pos.mpr h.1) (Real.sqrt_pos.mpr h.2)).ne'

def matrices (g h : Field) (x : Space) : Matrices :=
  (G g x,G h x,(d g h)⁻¹ • (G g x - G h x))

def state (g h : Field) (u : Seed) (σ : Sign) (w : Sphere) (x : Space) : State :=
  (matrices g h x,q u σ (x,w))

theorem form_smul (t : ℝ) (Y : Mat 3) (v : Space) : form (t • Y) v v = t * form Y v v := by
  simp only [RicciCoordinates.form_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem lower_form {Y : Mat 3} (hy : ‖Y - 1‖ ≤ 1/2) {v : Space} (hv : 3/4 ≤ ‖v‖) :
    1/8 ≤ form Y v v := by
  have he := (form_bound (Y-1) v).trans (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  rw [form_sub,form_one,real_inner_self_eq_norm_sq] at he
  nlinarith [(abs_le.mp he).1]

variable {g h : Field} {u : Seed} (D : Input g h u)
include D

theorem Input.matrices_smooth : ContDiff ℝ ∞ (matrices g h) :=
  D.data.physical.inverse.smooth.prodMk (D.data.background.inverse.smooth.prodMk
    ((D.data.physical.inverse.smooth.sub D.data.background.inverse.smooth).const_smul _))

theorem Input.state_smooth (σ : Sign) (w : Sphere) : ContDiff ℝ ∞ (state g h u σ w) :=
  D.matrices_smooth.prodMk (Differentiate.slice (Inversion.q_smooth D.data σ) w)

theorem Input.state_valid (σ : Sign) (w : Sphere) (x : Space) : valid (state g h u σ w x) :=
  ⟨Inversion.square_pos D.data D.data.physical σ (x,w),
    Inversion.square_pos D.data D.data.background σ (x,w)⟩

theorem Input.normalized (x : Space) : d g h • (matrices g h x).2.2 = G g x - G h x := by
  by_cases hd : d g h = 0
  · have hh := D.distance x
    rw [hd,mul_zero,norm_le_zero_iff] at hh
    rw [hd,zero_smul,hh]
  exact smul_inv_smul₀ hd _

theorem Input.matrices_bound (x : Space) : ‖matrices g h x‖ ≤ 4 := by
  have hi : ‖(1 : Mat 3)‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    norm_num [frobenius_norm_sq,Fin.sum_univ_three,Matrix.one_apply]
  have hv := D.d_le
  refine max_le ?_ (max_le ?_ ?_)
  · change ‖G g x‖ ≤ 4
    linarith [norm_le_norm_sub_add (G g x) 1,D.first_near x]
  · change ‖G h x‖ ≤ 4
    linarith [norm_le_norm_sub_add (G h x) 1,D.second_near x]
  change ‖(d g h)⁻¹ • (G g x - G h x)‖ ≤ 4
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (d_nonneg _ _))]
  rcases (d_nonneg g h).eq_or_lt with hd|hd
  · rw [← hd,inv_zero,zero_mul]; norm_num
  rw [inv_mul_le_iff₀ hd]
  linarith only [D.distance x,hd]

theorem Input.speed_eq (σ : Sign) (x : Space) (w : Sphere) :
    speed g h u σ (x,w) = d g h * coeff (state g h u σ w x) := by
  let s := state g h u σ w x
  have hv : valid s := D.state_valid σ w x
  have he : d g h * numerator s = first s - second s := by
    change d g h * form (matrices g h x).2.2 s.2 s.2 =
      form (G g x) s.2 s.2 - form (G h x) s.2 s.2
    rw [← form_smul,D.normalized,form_sub]
  change √(first s) - √(second s) = d g h * (numerator s / (√(first s) + √(second s)))
  rw [← mul_div_assoc,he,eq_div_iff (add_pos (Real.sqrt_pos.mpr hv.1)
    (Real.sqrt_pos.mpr hv.2)).ne',mul_comm,← sq_sub_sq,Real.sq_sqrt hv.1.le,Real.sq_sqrt hv.2.le]

end Curvature.Initial.PhysicalVelocity
