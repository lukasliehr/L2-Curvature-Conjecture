import Curvature.Optical.Bootstrap.Joint.Coefficients.Energy
import Curvature.Optical.Bootstrap.WeakRay.Columns.Mixed

/-!
# Ray inputs to the joint coefficient estimate

Step 2 of `st:fd112-2:mass` uses only the four prefix ray bounds.
Keep their original sum, and use the exact trace and trace-free
operator bounds when passing to the two outgoing coefficients.
The logarithmic lapse gradient has the smaller bound of order η.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Coefficients

open Sharp (X Cutoff time slab Q xt)
open Sharp.Frame (ListSpace SlabField)
open Heat (Profiles)
open WeakRay.Columns (mixed_le)
open Resolvent (traceScalar)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {V : Type*} [NormedAddCommGroup V]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem ray_length (F : SlabField 0 r) : Q s (A.setting.list F) = A.broad.Q F := by
  refine Eq.trans ?_ (Sharp.Q_congr (A.broad.planar_ae F))
  change Q s (A.setting.list F) = Q s (fun z => ‖A.setting.list F z‖)
  simp only [Q,xt,eLpNorm_norm]

theorem scalar_length (f : PlaneEvent → ℝ) : Q s f = A.broad.Q (scalarField f) := by
  rw [← ray_length]
  have he (z) : ‖A.setting.list (scalarField f) z‖ = ‖f z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_subsingleton _ Fin.elim0,Resolvent.scalar_entry]
  unfold Q xt
  exact eLpNorm_congr_ae (.of_forall fun _ => eLpNorm_congr_norm_ae
    (.of_forall fun _ => (he _).symm))

theorem prefix_rays :
    Q s (A.setting.list A.setting.χ) + Q s A.setting.defect +
      Q s (A.setting.list A.setting.kappaBar) + Q s (A.setting.list A.setting.zeta) ≤
        ENNReal.ofReal h := by
  rw [ray_length,scalar_length A,ray_length,ray_length]
  exact A.bounds.rays

theorem identity_norm : ‖Trace.identity‖ = √2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← real_inner_self_eq_norm_sq,Mass.inner_two]
  norm_num [Fin.sum_univ_two,Trace.identity]

theorem trace_bound (u : ListSpace 2) : ‖traceScalar u‖ ≤ √2 * ‖u‖ := by
  have he : traceScalar u = ⟪Trace.identity,u⟫_ℝ := by
    change (∑ i, u ![i,i]) = _
    rw [Mass.inner_two]
    simp [Trace.identity,Fin.sum_univ_two]
  rw [he,← identity_norm]
  exact norm_inner_le_norm _ _

theorem H_ray : Q s (A.setting.list A.H) ≤ Q s (A.setting.list A.setting.χ) := by
  refine le_trans (b := ENNReal.ofReal 1 * Q s (A.setting.list A.setting.χ))
    (mixed_le ⊤ 2 (fun z hz => ?_)) (by rw [ENNReal.ofReal_one,one_mul])
  rw [one_mul]
  change ‖A.setting.list (A.removed A.setting.χ) z‖ ≤ _
  rw [A.removed_list hz (A.outgoing_symm hz)]
  exact Resolvent.Columns.norm_stf _

theorem tau_ray :
    Q s A.tau ≤ ENNReal.ofReal (√2) * Q s (A.setting.list A.setting.χ) := by
  apply mixed_le
  intro z hz
  have he : A.tau z = traceScalar (A.setting.list A.setting.χ z) := by
    rw [traceScalar,ContinuousLinearMap.comp_apply,← A.trace_list hz]
    exact (Resolvent.scalar_entry A A.tau z).symm
  rw [he]
  exact trace_bound _

theorem trace_rays :
    Q s (A.setting.list A.H) + Q s A.tau ≤ ENNReal.ofReal ((1+√2)*h) := by
  have hh : Q s (A.setting.list A.setting.χ) ≤ ENNReal.ofReal h :=
    (le_self_add.trans (le_self_add.trans le_self_add)).trans (prefix_rays A)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one,one_add_mul]
  exact add_le_add ((H_ray A).trans hh) ((tau_ray A).trans (mul_le_mul_right hh _))

theorem v_ray : Q s (A.setting.list A.v) ≤ ENNReal.ofReal (base K₀ * η) := by
  have he : A.setting.length A.v =ᵐ[slab s] fun z => ‖A.setting.list A.v z‖ :=
    (RaySup.mem_strip s).mono fun _ hz => A.setting.list_length A.v hz
  have hh := A.lapse_ray
  rw [Sharp.Q_congr he,← mul_assoc] at hh
  have hv : Q s (A.setting.list A.v) = Q s (fun z => ‖A.setting.list A.v z‖) := by
    simp only [Q,xt,eLpNorm_norm]
  rw [hv]
  exact promote A.positive.le ((mul_le_mul_of_nonneg_left (le_abs_self K₀)
    (by norm_num : (0:ℝ) ≤ 2)).trans (base_bounds _).1) hh

include A in
theorem prefix_base {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal h) :
    x ≤ ENNReal.ofReal (base K₀ * h) :=
  hx.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left A.input.ray.1
    (one_le_two.trans (two_le_base _))))

theorem H_ray_base : Q s (A.setting.list A.H) ≤ ENNReal.ofReal (base K₀ * h) :=
  prefix_base A ((H_ray A).trans ((le_self_add.trans (le_self_add.trans le_self_add)).trans
    (prefix_rays A)))

theorem tau_ray_base : Q s A.tau ≤ ENNReal.ofReal (base K₀ * h) := by
  have hh : Q s (A.setting.list A.setting.χ) ≤ ENNReal.ofReal h :=
    (le_self_add.trans (le_self_add.trans le_self_add)).trans (prefix_rays A)
  have ht : √2 ≤ base K₀ := (Real.sqrt_le_iff.mpr (by norm_num : (0:ℝ) ≤ 2 ∧ (2:ℝ) ≤ 2^2)).trans
    (two_le_base _)
  rw [ENNReal.ofReal_mul (base_pos _).le]
  exact (tau_ray A).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) hh)

theorem ray_add {f g : PlaneEvent → V} (hf : ContinuousOn f (Planar.strip s))
    (hg : ContinuousOn g (Planar.strip s)) :
    Q s (f+g) ≤ Q s f + Q s g := by
  have hr (u : PlaneEvent → V) :
      ∀ᵐ x ∂volume, eLpNorm (fun t => u (t,x)) 2 (time s) ≤ Q s u := by
    filter_upwards [enorm_ae_le_eLpNormEssSup
      (fun x => eLpNorm (fun t => u (t,x)) 2 (time s)) volume] with x hx
    rwa [enorm_eq_self] at hx
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [hr f,hr g] with x hx hy
  rw [enorm_eq_self]
  exact (eLpNorm_add_le ((RaySup.ray hf x).aestronglyMeasurable measurableSet_Icc)
    ((RaySup.ray hg x).aestronglyMeasurable measurableSet_Icc)
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hx hy)

end Curvature.Optical.Bootstrap.Joint.Coefficients
