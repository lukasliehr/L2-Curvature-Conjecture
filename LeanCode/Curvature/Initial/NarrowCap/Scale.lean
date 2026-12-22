import Curvature.Initial.NarrowCap.Taylor
import Curvature.Initial.NarrowCap.Exponential

/-!
# Frequency scales and rectangular line derivatives

For `st:initial-coercivity:narrow-cap`, each angular direction
produces a factor h. A radial derivative removes r altogether.
These product formulas only require the corresponding derivatives
of the smooth disk phase.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Rectangular (Point box region Partial Controlled)

structure Scales (B R Λ h : ℝ) : Prop where
  ratio : 2 ≤ B
  radius : 1 ≤ R
  frequency : 1 ≤ Λ
  width : 0 < h
  narrow : h ≤ Λ^(-1/2:ℝ)
  disk : R*h ≤ π/2

def domain (B R : ℝ) := box (1/B) (B-1/B) R

namespace Scales
variable {B R Λ h : ℝ} (s : Scales B R Λ h)
include s

theorem positive : 0 < B ∧ 0 < R ∧ 0 < Λ :=
  ⟨by linarith [s.ratio],zero_lt_one.trans_le s.radius,zero_lt_one.trans_le s.frequency⟩

theorem interval : 0 < B-1/B := by
  have hb := s.positive.1
  rw [sub_pos,div_lt_iff₀ hb]
  nlinarith [s.ratio]

theorem square : Λ*h*h ≤ 1 := by
  have he : Λ*(Λ^(-1/2:ℝ))^2 = 1 := by
    have hl := s.positive.2.2
    rw [← Real.rpow_mul_natCast hl.le,show (-1/2:ℝ) * ((2:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ hl.ne']
  rw [mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.width.le s.narrow 2) s.positive.2.2.le).trans_eq he

omit s in
theorem interval_mem {u : Point} (hu : u ∈ domain B R) : 1/B ≤ u.1 ∧ u.1 ≤ B :=
  ⟨hu.1.1,by simpa only [add_sub_cancel] using hu.1.2⟩

theorem small {u : Point} (hu : u ∈ domain B R) : h • u.2 ∈ smallDisk := by
  rw [smallDisk,mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg s.width.le,mul_comm]
  exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hu.2) s.width.le).trans s.disk

end Scales

def radial (D h : ℝ) (P : Plane → ℝ) (u : Point) : ℂ := ↑(D * P (h • u.2)) * Complex.I

def phase (D h : ℝ) (P : Plane → ℝ) (u : Point) : ℂ := (u.1 : ℂ) * radial D h P u

variable {B R Λ h D M : ℝ} (s : Scales B R Λ h) {P : Plane → ℝ}

theorem radial_partial (l L R D h : ℝ) (P : Plane → ℝ) :
    Partial l L R 0 (phase D h P) (radial D h P) := by
  intro u _
  have ht : HasDerivAt (fun t : ℝ => ((u.1 + t : ℝ) : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add u.1).ofReal_comp
  simpa only [phase,radial,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Rectangular.axis,Matrix.cons_val_zero,smul_zero,add_zero,smul_eq_mul,mul_one,one_mul] using!
    ht.mul_const (radial D h P u)

include s

theorem angular_partial (D : ℝ) (hp : ContDiffOn ℝ ∞ P disk) (i : Fin 2) :
    Partial (1/B) (B-1/B) R i.succ (phase D h P)
      (phase (D*h) h (velocity P (axis i))) := by
  intro u hu
  have hu' : u ∈ domain B R := ⟨Ioo_subset_Icc_self hu.1,ball_subset_closedBall hu.2⟩
  have hd := (hp.contDiffAt (isOpen_ball.mem_nhds (Coercivity.disk_subset (s.small hu')))).differentiableAt
    (by simp)
  have he : HasDerivAt (fun t : ℝ => h • (u.2 + t • axis i)) (h • axis i) 0 :=
    by simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add u.2).const_smul h
  have ht := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
  have hh := ((ht.const_mul D).ofReal_comp.mul_const Complex.I).const_mul (u.1:ℂ)
  have hi : Rectangular.axis i.succ = (0,axis i) := by fin_cases i <;> rfl
  simp only [phase,radial,hi,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero]
  refine hh.congr_deriv ?_
  simp only [map_smul,smul_eq_mul,velocity,Complex.ofReal_mul,mul_assoc]

theorem control (hp : ContDiffOn ℝ ∞ P disk) (hm : 0 ≤ M)
    (ht : ∀ u ∈ domain B R, |D * P (h • u.2)| ≤ M) :
    Controlled (1/B) (B-1/B) R (B*M) (phase D h P) ∧
    Controlled (1/B) (B-1/B) R (B*M) (radial D h P) := by
  have hh : ContinuousOn (fun u : Point => P (h • u.2)) (domain B R) :=
    hp.continuousOn.comp (continuous_snd.const_smul h).continuousOn
      fun _ hu => Coercivity.disk_subset (s.small hu)
  have hc : ContinuousOn (radial D h P) (domain B R) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hh)).mul continuousOn_const
  have he (u) (hu : u ∈ domain B R) : ‖radial D h P u‖ ≤ M := by
    rw [radial,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact ht _ hu
  refine ⟨⟨(Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul hc,?_⟩,
    ⟨hc,fun u hu => (he u hu).trans (le_mul_of_one_le_left hm (by linarith [s.ratio]))⟩⟩
  intro u hu
  obtain ⟨hl,hr⟩ := Scales.interval_mem hu
  rw [phase,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    ((one_div_pos.mpr s.positive.1).le.trans hl)]
  exact mul_le_mul hr (he _ hu) (norm_nonneg _) s.positive.1.le

end Curvature.Initial.NarrowCap
