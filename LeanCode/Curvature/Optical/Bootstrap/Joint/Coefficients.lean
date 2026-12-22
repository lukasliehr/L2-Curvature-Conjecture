import Curvature.Optical.Bootstrap.Joint.Coefficients.Combined

/-!
# Common coefficient estimates in the two transport rows

Step 2 of `st:fd112-2:mass`. The two bounds of the integrated
lemma give the same multiplier constant before and after the
lapse is inserted. For the lapse differential use the smaller
ray bound for the logarithmic derivative. All coefficients are
the actual smooth parallel lists of the selected face.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Coefficients

open Sharp (X Cutoff slab Q)
open Sharp.Euclidean (M energy)
open Heat (Profiles)
open Planar (strip)
open BroadFace.Chart (dP)
open Integrated (dnCost)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : PlaneEvent → V}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem cost_nonneg (K₀ : ℝ) : 0 ≤ cost K₀ := (cost_pos _).le

theorem multiplier {b δ R : ℝ} (hf : Bound s η δ b f) (hb : b ≤ width K₀)
    (hδ : 0 ≤ δ) (h₁ : η ≤ R) (h₂ : δ ≤ R) :
    M s f ≤ ENNReal.ofReal (cost K₀ * R) ∧
    M s (A.setting.n • f) ≤ ENNReal.ofReal (cost K₀ * R) := by
  have hw := (base_pos _).le.trans (base_le_width K₀)
  have he := (promote A.positive.le hb hf.size).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left h₁ hw))
  have hq := (promote hδ hb hf.ray).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left h₂ hw))
  have hl := ENNReal.ofReal_le_ofReal (le_abs_self (dnCost K₀))
  have hk : (1 + ENNReal.ofReal (dnCost K₀)) * energy s f + Q s f ≤
      ENNReal.ofReal (cost K₀ * R) := by
    refine (add_le_add (mul_le_mul' (add_le_add le_rfl hl) he) hq).trans_eq ?_
    rw [cost,mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + |dnCost K₀|),
      ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _),ENNReal.ofReal_ofNat]
    ring
  obtain ⟨hu,hv⟩ := A.multiplier_energy (hf.size.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hu.trans ((add_le_add (le_mul_of_one_le_left zero_le le_self_add) le_rfl).trans hk),
    hv.trans hk⟩

theorem multiplier_face {b : ℝ} (hf : Bound s η h b f) (hb : b ≤ width K₀) :
    M s f ≤ ENNReal.ofReal (cost K₀ * (h+η)) ∧
    M s (A.setting.n • f) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  multiplier A hf hb A.input.ray.1 (le_add_of_nonneg_left A.input.ray.1)
    (le_add_of_nonneg_right A.positive.le)

theorem H_smooth : ContDiffOn ℝ ∞ (A.setting.list A.H) (strip s) := (shear A).smooth

theorem nH_smooth : ContDiffOn ℝ ∞ (A.setting.n • A.setting.list A.H) (strip s) :=
  A.setting.n_smooth.smul (H_smooth A)

theorem tau_smooth : ContDiffOn ℝ ∞ A.tau (strip s) := (expansion A).smooth

theorem nTau_smooth : ContDiffOn ℝ ∞ (A.setting.n * A.tau) (strip s) :=
  A.setting.n_smooth.mul (tau_smooth A)

theorem nZetaDiff_smooth : ContDiffOn ℝ ∞ (A.setting.n • Mass.zetaDiff A) (strip s) :=
  A.setting.n_smooth.smul (difference A).smooth

theorem dn_smooth : ContDiffOn ℝ ∞ (A.setting.list (dP A.setting.n)) (strip s) :=
  Massive.Commutator.list_smooth A.setting (Trace.dP_smooth A.duration A.setting.n_smooth)

theorem H_M : M s (A.setting.list A.H) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (multiplier_face A (shear A) (base_le_width _)).1

theorem nH_M : M s (A.setting.n • A.setting.list A.H) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (multiplier_face A (shear A) (base_le_width _)).2

theorem tau_M : M s A.tau ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (multiplier_face A (expansion A) (base_le_width _)).1

theorem nTau_M : M s (A.setting.n * A.tau) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (multiplier_face A (expansion A) (base_le_width _)).2

theorem D₀_M : M s (Trace.D₀ A) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (multiplier_face A (trace A) (le_max_right _ _)).2

theorem nZetaDiff_M : M s (A.setting.n • Mass.zetaDiff A) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (multiplier_face A (difference A) (le_max_left _ _)).2

theorem dn_M : M s (A.setting.list (dP A.setting.n)) ≤ ENNReal.ofReal (cost K₀ * η) := by
  have he : A.setting.list (dP A.setting.n) =ᵐ[slab s] A.setting.n • A.setting.list A.v := by
    filter_upwards [RaySup.mem_strip s] with z hz
    rw [Hodge.Setting.list,A.dP_eq hz,map_smul]
    rfl
  rw [Sharp.Euclidean.M_congr he]
  exact (multiplier A (logLapse A) (base_le_width _) A.positive.le le_rfl le_rfl).2

omit [FiniteDimensional ℝ V] in
theorem ray_le_M (s : ℝ) (f : PlaneEvent → V) : Q s f ≤ M s f := by
  unfold M
  split
  · exact le_add_self
  exact le_top

theorem H_Q : Q s (A.setting.list A.H) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (ray_le_M _ _).trans (H_M A)

theorem nH_Q : Q s (A.setting.n • A.setting.list A.H) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (ray_le_M _ _).trans (nH_M A)

theorem tau_Q : Q s A.tau ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (ray_le_M _ _).trans (tau_M A)

theorem nTau_Q : Q s (A.setting.n * A.tau) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (ray_le_M _ _).trans (nTau_M A)

theorem D₀_Q : Q s (Trace.D₀ A) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (ray_le_M _ _).trans (D₀_M A)

theorem nZetaDiff_Q : Q s (A.setting.n • Mass.zetaDiff A) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (ray_le_M _ _).trans (nZetaDiff_M A)

theorem dn_Q : Q s (A.setting.list (dP A.setting.n)) ≤ ENNReal.ofReal (cost K₀ * η) :=
  (ray_le_M _ _).trans (dn_M A)

theorem v_Q : Q s (A.setting.list A.v) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (from_base A (v_ray A)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left A.input.ray.1) (cost_nonneg _)))

include A in
private theorem promote_ray {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal h) :
    x ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  (prefix_base A hx).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul ((base_le_width _).trans (width_le_cost _))
      (le_add_of_nonneg_right A.positive.le) A.input.ray.1 (cost_nonneg _)))

theorem chi_Q :
    Q s (A.setting.list A.setting.χ) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  promote_ray A ((le_self_add.trans (le_self_add.trans le_self_add)).trans (prefix_rays A))

theorem defect_Q : Q s A.setting.defect ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  promote_ray A ((le_add_self.trans (le_self_add.trans le_self_add)).trans (prefix_rays A))

theorem kappaBar_Q :
    Q s (A.setting.list A.setting.kappaBar) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  promote_ray A ((le_add_self.trans le_self_add).trans (prefix_rays A))

theorem zeta_Q :
    Q s (A.setting.list A.setting.zeta) ≤ ENNReal.ofReal (cost K₀ * (h+η)) :=
  promote_ray A (le_add_self.trans (prefix_rays A))

end Curvature.Optical.Bootstrap.Joint.Coefficients
