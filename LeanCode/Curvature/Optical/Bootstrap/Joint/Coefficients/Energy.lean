import Curvature.Optical.Bootstrap.Joint.Trace
import Curvature.Optical.Bootstrap.Joint.Mass.Products
import Curvature.Optical.Bootstrap.Joint.Cap.Initial
import Curvature.Optical.Bootstrap.Resolvent.Optical
import Curvature.Optical.Bootstrap.Resolvent.Products.Lapse
import Curvature.Optical.Bootstrap.Integrated

/-!
# Energies of the coefficients in the coupled transport system

In step 2 of `st:fd112-2:mass`, take the incoming trace and the
incoming shear by fixed maps on the full real lists. The expansion,
its incoming counterpart and the scalar defect are real scalars.
The same numerical bound will cover the ray and multiplier estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Coefficients

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_congr)
open Heat (Profiles)
open Resolvent (traceScalar energy_linear energy_isometry)
open Low (flat vCost)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def insert (c : ℝ) : ℝ →L[ℝ] ListSpace 2 :=
  c • ContinuousLinearMap.toSpanSingleton ℝ Trace.identity

def base (K₀ : ℝ) :=
  max 2 (max (2 * |K₀|) (max (Resolvent.fieldCost K₀) (max (flat K₀ 1)
    (max (vCost K₀) (max (20 * ‖Cap.entry‖ * flat K₀ 0)
      (max (20 * ‖traceScalar‖ * Resolvent.fieldCost K₀)
        (20 * ‖Massive.stfProject ℝ‖ * Resolvent.fieldCost K₀)))))))

def traceWidth (b : ℝ) :=
  2 * (b + 2 * (20 * ‖insert (3/2)‖ * b + 20 * ‖insert 1‖ * b))

def width (K₀ : ℝ) := max (4 * base K₀) (traceWidth (base K₀))

def cost (K₀ : ℝ) := (2 + |Integrated.dnCost K₀|) * width K₀

theorem two_le_base (K₀ : ℝ) : 2 ≤ base K₀ := le_max_left _ _

theorem base_pos (K₀ : ℝ) : 0 < base K₀ := zero_lt_two.trans_le (two_le_base _)

theorem base_le_width (K₀ : ℝ) : base K₀ ≤ width K₀ :=
  (le_mul_of_one_le_left (base_pos _).le (by norm_num : (1:ℝ) ≤ 4)).trans (le_max_left _ _)

theorem width_le_cost (K₀ : ℝ) : width K₀ ≤ cost K₀ :=
  le_mul_of_one_le_left ((base_pos _).le.trans (base_le_width _))
    (one_le_two.trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem cost_pos (K₀ : ℝ) : 0 < cost K₀ :=
  ((base_pos _).trans_le (base_le_width _)).trans_le (width_le_cost _)

theorem base_bounds (K₀ : ℝ) :
    2 * |K₀| ≤ base K₀ ∧ Resolvent.fieldCost K₀ ≤ base K₀ ∧
    flat K₀ 1 ≤ base K₀ ∧ vCost K₀ ≤ base K₀ ∧
    20 * ‖Cap.entry‖ * flat K₀ 0 ≤ base K₀ ∧
    20 * ‖traceScalar‖ * Resolvent.fieldCost K₀ ≤ base K₀ ∧
    20 * ‖Massive.stfProject ℝ‖ * Resolvent.fieldCost K₀ ≤ base K₀ := by
  have hh : 2 ≤ base K₀ ∧ _ := (max_le_iff.mp (le_refl (base K₀)))
  simpa only [max_le_iff] using hh.2

theorem promote {a b k : ℝ} {x : ℝ≥0∞} (hk : 0 ≤ k) (hab : a ≤ b)
    (hx : x ≤ ENNReal.ofReal (a*k)) : x ≤ ENNReal.ofReal (b*k) :=
  hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab hk))

theorem energy_neg (f : PlaneEvent → V) : energy s (-f) = energy s f :=
  energy_isometry (s := s) (LinearIsometryEquiv.neg ℝ) f

theorem energy_sum {a b : ℝ} {f g : PlaneEvent → V}
    (hs : 0 < s) (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : energy s f ≤ ENNReal.ofReal (a*η)) (hg : energy s g ≤ ENNReal.ofReal (b*η)) :
    energy s (f+g) ≤ ENNReal.ofReal (2*(a+b)*η) := by
  have hn := (energy_neg (s := s) g).trans_le hg
  rw [← sub_neg_eq_add,mul_assoc,add_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_add (mul_nonneg ha hη) (mul_nonneg hb hη)]
  exact (Low.energy_sub hs (hf.trans_lt ENNReal.ofReal_lt_top)
    (hn.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_right (add_le_add hf hn) _)

theorem defect_base : energy s A.setting.defect ≤ ENNReal.ofReal (base K₀ * η) := by
  have he : Cap.entry ∘ A.setting.list (scalarField A.setting.defect) = A.setting.defect :=
    funext (Cap.scalar_entry A _)
  rw [← he]
  exact promote A.positive.le (base_bounds K₀).2.2.2.2.1
    (energy_linear C Cap.entry (A.flat_size A.defect_smooth A.defect))

theorem tauBar_base : energy s A.tauBar ≤ ENNReal.ofReal (base K₀ * η) := by
  have he : A.tauBar =ᵐ[slab s] traceScalar ∘ A.setting.list A.setting.χBar := by
    filter_upwards [RaySup.mem_strip s] with z hz
    rw [Function.comp_apply,traceScalar,ContinuousLinearMap.comp_apply,← A.trace_list hz]
    exact (Resolvent.scalar_entry A A.tauBar z).symm
  rw [energy_congr he]
  exact promote A.positive.le (base_bounds K₀).2.2.2.2.2.1
    (energy_linear C traceScalar (Resolvent.incoming_energy A))

theorem HBar_base : energy s (A.setting.list A.HBar) ≤ ENNReal.ofReal (base K₀ * η) := by
  have he : A.setting.list A.HBar =ᵐ[slab s] Massive.stfProject ℝ ∘ A.setting.list A.setting.χBar :=
    (RaySup.mem_strip s).mono fun _ hz =>
      A.removed_list (F := A.setting.χBar) hz (A.incoming_symm hz)
  rw [energy_congr he]
  exact promote A.positive.le (base_bounds K₀).2.2.2.2.2.2
    (energy_linear C (Massive.stfProject ℝ) (Resolvent.incoming_energy A))

theorem kappa_base : energy s (A.setting.list A.setting.kappa) ≤ ENNReal.ofReal (base K₀ * η) :=
  promote A.positive.le (base_bounds K₀).2.2.1 (A.flat_size (CutTrace.kappa_smooth A.setting) A.kappa)

theorem v_base : energy s (A.setting.list A.v) ≤ ENNReal.ofReal (base K₀ * η) :=
  promote A.positive.le (base_bounds K₀).2.2.2.1 A.v_flat

include A in
theorem from_field {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (Resolvent.fieldCost K₀ * η)) :
    x ≤ ENNReal.ofReal (base K₀ * η) :=
  promote A.positive.le (base_bounds K₀).2.1 hx

include A in
theorem from_base {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (base K₀ * η)) :
    x ≤ ENNReal.ofReal (cost K₀ * η) :=
  promote A.positive.le ((base_le_width _).trans (width_le_cost _)) hx

theorem H_energy : energy s (A.setting.list A.H) ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (from_field A (Resolvent.shear_energy A))

theorem tau_energy : energy s A.tau ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (from_field A (Resolvent.tau_scalar_energy A))

theorem kappa_energy : energy s (A.setting.list A.setting.kappa) ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (kappa_base A)

theorem v_energy : energy s (A.setting.list A.v) ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (v_base A)

theorem HBar_energy : energy s (A.setting.list A.HBar) ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (HBar_base A)

theorem tauBar_energy : energy s A.tauBar ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (tauBar_base A)

theorem zeta_energy : energy s (A.setting.list A.setting.zeta) ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (from_field A (Resolvent.zeta_energy A))

theorem kappaBar_energy :
    energy s (A.setting.list A.setting.kappaBar) ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (from_field A (Resolvent.kappaBar_energy A))

theorem defect_energy : energy s A.setting.defect ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (defect_base A)

theorem chi_energy : energy s (A.setting.list A.setting.χ) ≤ ENNReal.ofReal (cost K₀ * η) :=
  from_base A (from_field A (Resolvent.chi_energy A))

theorem kappaZeta_energy :
    energy s (A.setting.list A.setting.kappa + A.setting.list A.setting.zeta) ≤
      ENNReal.ofReal (cost K₀ * η) := by
  have hh := energy_sum A.duration A.positive.le (base_pos _).le (base_pos _).le
    (kappa_base A) (from_field A (Resolvent.zeta_energy A))
  rw [show 2 * (base K₀ + base K₀) = 4 * base K₀ from by ring] at hh
  exact promote A.positive.le ((le_max_left _ _).trans (width_le_cost _)) hh

end Curvature.Optical.Bootstrap.Joint.Coefficients
