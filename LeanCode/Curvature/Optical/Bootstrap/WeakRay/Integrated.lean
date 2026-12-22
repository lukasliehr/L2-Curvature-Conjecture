import Curvature.Optical.Bootstrap.Integrated
import Curvature.Optical.Bootstrap.Fourier
import Curvature.Optical.Bootstrap.Resolvent.Products.Linear

/-!
# Terminal integrals in the weighted ray estimate

For `st:fd112-2:weak-ray` use the continuous L² primitive at the
final time to read each Fourier block. Keep the ray integrability
statement with the estimate, so sums of the two kinds of integrands
give the actual integral on one full-measure set of spatial labels.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff time slab realProject primitive Q)
open Sharp.Euclidean (energy energy_finite_iff M M_eq)
open Sobolev (L2Class HasWeakDeriv)
open Fourier.ProductL2 (slice)
open Planar.Bands (realFourier)
open Massive.EnergySpace (components_iff)
open Resolvent (mixed mixed_mem)

variable {s : ℝ} {C : Cutoff} {u w : PlaneEvent → ℝ} {B D : ℝ≥0∞}

def TerminalBound (C : Cutoff) (s : ℝ) (u : PlaneEvent → ℝ) (B : ℝ≥0∞) : Prop :=
  ∃ a : L2Class 2 ℝ, (⇑a =ᵐ[volume] fun x => ∫ t in Icc 0 s, u (t,x)) ∧
    (∑' j, ‖realProject C j a‖ₑ) ≤ B ∧
    ∀ᵐ x ∂volume, Integrable (fun t => u (t,x)) (time s)

namespace TerminalBound

theorem of_output (hs : 0 < s) (ho : Planar.Euclidean.Output s u)
    (hb : realFourier C ⊤ s (primitive s u) ≤ B) : TerminalBound C s u B := by
  have ht := right_mem_Icc.mpr hs.le
  refine ⟨slice volume (primitive s u) s,(ho.slice_ae ht).trans ?_,le_trans ?_ hb,ho.rays⟩
  · filter_upwards [ho.rays] with x hx
    exact Sharp.primitive_eq_volume ht (hasFiniteIntegral_iff_enorm.mp hx.2)
  exact ENNReal.tsum_le_tsum (Blocks.at_time C hs ho.continuous EventuallyEq.rfl ht)

theorem mono (hu : TerminalBound C s u B) (h : B ≤ D) : TerminalBound C s u D := by
  obtain ⟨a,ha,hb,hi⟩ := hu
  exact ⟨a,ha,hb.trans h,hi⟩

theorem congr_ae (hu : TerminalBound C s u B) (h : u =ᵐ[slab s] w) : TerminalBound C s w B := by
  obtain ⟨a,ha,hb,hi⟩ := hu
  have he := Sharp.ae_rays h
  exact ⟨a,ha.trans (he.mono fun _ hx => integral_congr_ae hx),hb,
    (hi.and he).mono fun _ hx => hx.1.congr hx.2⟩

theorem add (hu : TerminalBound C s u B) (hw : TerminalBound C s w D) :
    TerminalBound C s (u+w) (B+D) := by
  obtain ⟨a,ha,hb,hi⟩ := hu
  obtain ⟨b,hb',hd,hj⟩ := hw
  refine ⟨a+b,(Lp.coeFn_add _ _).trans ((ha.add hb').trans ?_),le_trans ?_ (add_le_add hb hd),
    (hi.and hj).mono fun _ h => h.1.add h.2⟩
  · filter_upwards [hi,hj] with x hx hy
    exact (integral_add hx hy).symm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [map_add]
  exact enorm_add_le _ _

theorem smul (hu : TerminalBound C s u B) (c : ℝ) :
    TerminalBound C s (c • u) (ENNReal.ofReal |c| * B) := by
  obtain ⟨a,ha,hb,hi⟩ := hu
  refine ⟨c • a,(Lp.coeFn_smul c a).trans ?_,?_,hi.mono fun _ hx => hx.smul c⟩
  · filter_upwards [ha] with x hx
    simp only [Pi.smul_apply,hx,integral_smul]
  simp only [map_smul,enorm_smul,ENNReal.tsum_mul_left]
  rw [← ofReal_norm,Real.norm_eq_abs]
  exact mul_le_mul_right hb _

theorem sub (hu : TerminalBound C s u B) (hw : TerminalBound C s w D) :
    TerminalBound C s (u-w) (B+D) := by
  simpa only [neg_one_smul,abs_neg,abs_one,ENNReal.ofReal_one,one_mul,sub_eq_add_neg]
    using hu.add (hw.smul (-1))

end TerminalBound

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def terminalCost := max 1 (max
  (Integrated.derivativeCost (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
  (Integrated.coeffCost (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)))

theorem terminalCost_one : 1 ≤ terminalCost E := le_max_left _ _

variable {E} (C : Cutoff) {v P g : PlaneEvent → E}

theorem derivative_terminal (hs : 0 < s) (hv : energy s v < ⊤) (hp : energy s P < ⊤)
    (hw : Hodge.WeakTime s P g) :
    TerminalBound C s (fun z => ⟪v z,g z⟫_ℝ)
      (ENNReal.ofReal (terminalCost E) * energy s v * energy s P) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨d⟩ := (components_iff hs).mp ((energy_finite_iff _).mp hv)
  obtain ⟨e⟩ := (components_iff hs).mp ((energy_finite_iff _).mp hp)
  obtain ⟨_,ho,hb⟩ := Integrated.derivative C (innerSL ℝ) hs d e
  have he : e.derivative =ᵐ[slab s] g := by
    rw [Sharp.slab_open]
    exact HasWeakDeriv.unique e.weak hw
  refine ((TerminalBound.of_output hs ho hb).mono ?_).congr_ae ?_
  · exact mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_left _ _))) _) _
  exact he.mono fun z hz => congrArg (fun y => ⟪v z,y⟫_ℝ) hz

theorem coefficient_terminal (hs : 0 < s) (hv : energy s v < ⊤) (hq : Q s v < ⊤)
    (hg : mixed C s g < ⊤) :
    TerminalBound C s (fun z => ⟪v z,g z⟫_ℝ)
      (ENNReal.ofReal (terminalCost E) * (energy s v + Q s v) * mixed C s g) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨d,hd⟩ := (energy_finite_iff _).mp hv
  have hm : M s v ≤ energy s v + Q s v := by
    rw [M_eq (d.sliceGradient.congr hd.symm EventuallyEq.rfl),Sharp.Euclidean.energy_of_ae hd]
    exact add_le_add (le_trans (le_trans le_add_self le_self_add) le_self_add) le_rfl
  obtain ⟨_,ho,_,hb⟩ := Integrated.coefficient C (innerSL ℝ) hs (d.v_mem.ae_eq hd.symm).1
    (hm.trans_lt (ENNReal.add_lt_top.mpr ⟨hv,hq⟩)) (mixed_mem hg)
  refine (TerminalBound.of_output hs ho (hb hg)).mono ?_
  exact mul_le_mul_left (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_right _ _))) hm) _

end Curvature.Optical.Bootstrap.WeakRay
