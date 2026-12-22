import Curvature.Optical.Bootstrap.Joint.Coefficients.Rays

/-!
# The two combined multipliers before inserting the lapse

For step 2 of `st:fd112-2:mass` use the constant metric list for
the expansion and the scalar defect. The negative of the sum of
the barred kappa and the torsion gives the remaining covector.
The energy uses η. The ray scale can be either h or η.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Coefficients

open Sharp (X Cutoff time slab Q xt)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open Planar (strip)
open Massive.Commutator (list_smooth)
open WeakRay.Columns (mixed_le)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

structure Bound (s η δ b : ℝ) (f : PlaneEvent → V) : Prop where
  nonneg : 0 ≤ b
  smooth : ContDiffOn ℝ ∞ f (strip s)
  size : energy s f ≤ ENNReal.ofReal (b*η)
  ray : Q s f ≤ ENNReal.ofReal (b*δ)

namespace Bound

variable {a b δ : ℝ} {f g : PlaneEvent → V} (hf : Bound s η δ a f)
    (hg : Bound s η δ b g)

include hf

theorem map (C : Cutoff) (hδ : 0 ≤ δ) (L : V →L[ℝ] W) :
    Bound s η δ (20 * ‖L‖ * a) (L ∘ f) := by
  have ha := hf.nonneg
  refine ⟨by positivity,L.contDiff.comp_contDiffOn hf.smooth,
    Resolvent.energy_linear C L hf.size,?_⟩
  have hh : Q s (L ∘ f) ≤ ENNReal.ofReal ‖L‖ * Q s f :=
    mixed_le ⊤ 2 (fun z _ => L.le_opNorm (f z))
  refine (hh.trans (mul_le_mul_right hf.ray _)).trans ?_
  rw [← ENNReal.ofReal_mul (norm_nonneg _),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
      (by norm_num : (1:ℝ) ≤ 20)) ha) hδ)

theorem neg : Bound s η δ a (-f) := by
  refine ⟨hf.nonneg,hf.smooth.neg,(energy_neg f).trans_le hf.size,?_⟩
  have he : Q s (-f) = Q s f := by
    unfold Q xt
    exact eLpNorm_congr_ae (.of_forall fun x => eLpNorm_neg (fun t => f (t,x)) _ _)
  exact he.trans_le hf.ray

include hg in
theorem add (hs : 0 < s) (hη : 0 ≤ η) (hδ : 0 ≤ δ) :
    Bound s η δ (2*(a+b)) (f+g) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  refine ⟨by positivity,hf.smooth.add hg.smooth,
    energy_sum hs hη ha hb hf.size hg.size,?_⟩
  refine (ray_add hf.smooth.continuousOn hg.smooth.continuousOn).trans
    ((add_le_add hf.ray hg.ray).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) one_le_two) hδ)

end Bound

theorem shear : Bound s η h (base K₀) (A.setting.list A.H) :=
  ⟨(base_pos _).le,Shear.smooth A,from_field A (Resolvent.shear_energy A),H_ray_base A⟩

theorem expansion : Bound s η h (base K₀) A.tau :=
  ⟨(base_pos _).le,A.setting.τ_smooth,from_field A (Resolvent.tau_scalar_energy A),tau_ray_base A⟩

theorem defect : Bound s η h (base K₀) A.setting.defect :=
  ⟨(base_pos _).le,A.setting.defect_smooth,defect_base A,
    prefix_base A ((le_add_self.trans (le_self_add.trans le_self_add)).trans (prefix_rays A))⟩

theorem zeta : Bound s η h (base K₀) (A.setting.list A.setting.zeta) :=
  ⟨(base_pos _).le,list_smooth A.setting A.setting.zeta_smooth,
    from_field A (Resolvent.zeta_energy A),prefix_base A (le_add_self.trans (prefix_rays A))⟩

theorem kappaBar : Bound s η h (base K₀) (A.setting.list A.setting.kappaBar) :=
  ⟨(base_pos _).le,list_smooth A.setting A.setting.kappaBar_smooth,
    from_field A (Resolvent.kappaBar_energy A),
    prefix_base A ((le_add_self.trans le_self_add).trans (prefix_rays A))⟩

theorem logLapse : Bound s η η (base K₀) (A.setting.list A.v) :=
  ⟨(base_pos _).le,list_smooth A.setting A.v_smooth,v_base A,v_ray A⟩

theorem difference : Bound s η h (4 * base K₀) (Mass.zetaDiff A) := by
  have hh := ((kappaBar A).neg.add (zeta A).neg A.duration A.positive.le A.input.ray.1)
  rw [show 2 * (base K₀ + base K₀) = 4 * base K₀ from by ring] at hh
  rw [Mass.zetaDiff,sub_eq_add_neg]
  exact hh

def traceField (z : PlaneEvent) :=
  A.setting.list A.H z + (3*A.tau z/2 + A.setting.defect z) • Trace.identity

theorem traceField_eq : traceField A = A.setting.list A.H +
    (insert (3/2) ∘ A.tau + insert 1 ∘ A.setting.defect) := by
  funext z
  simp only [traceField,Pi.add_apply,Function.comp_apply,insert,smul_apply,
    ContinuousLinearMap.toSpanSingleton_apply,← mul_smul,add_smul,one_mul]
  rw [show 3 * A.tau z / 2 = 3/2 * A.tau z from by ring]

theorem trace : Bound s η h (traceWidth (base K₀)) (traceField A) := by
  have hh := A.input.ray.1
  have ht := (expansion A).map C hh (insert (3/2))
  have hd := (defect A).map C hh (insert 1)
  rw [traceField_eq]
  exact (shear A).add (ht.add hd A.duration A.positive.le hh) A.duration A.positive.le hh

end Curvature.Optical.Bootstrap.Joint.Coefficients
