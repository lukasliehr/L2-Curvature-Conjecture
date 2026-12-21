import Curvature.Initial.ScalarAssembly.Rays
import Curvature.Initial.Bounds.Integral

/-!
# Bochner integration on rays

Definition 63.3, `st:scalar-assembly:setting` (N3). The actual inner
integral is set to zero on all exceptional input rays, including
ones where the amplitude vanishes. The angular integral is taken
with respect to round area and agrees pointwise with the Cartesian
integral. There is no exceptional set of spatial points.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space σ)
open Bounds (D Bounded kernel)
open Inversion (Seed)
open Coarea.Polar (radial weight lintegral_weight)
open Differentiate (unit normalization)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]

def rayKernel (v : Seed) (b : Space × Sphere → E) (f : Space → ℂ) (x : Space)
    (w : Sphere) (r : ℝ) :=
  r ^ 2 • kernel v b f x (r • w.val)

def ray (v : Seed) (b : Space × Sphere → E) (f : Space → ℂ) (x : Space) (w : Sphere) :=
  if rayMass f w < ⊤ then ∫ r, rayKernel v b f x w r ∂radial else 0

def polar (v : Seed) (b : Space × Sphere → E) (f : Space → ℂ) (x : Space) :=
  normalization • ∫ w, ray v b f x w ∂σ

variable {v : Seed} {b : Space × Sphere → E} {f g : Space → ℂ}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem rayKernel_eq (v : Seed) (b : Space × Sphere → E) (f : Space → ℂ) (x : Space)
    (w : Sphere) {r : ℝ} (hr : 0 < r) :
    rayKernel v b f x w r = r^2 •
      (Complex.exp (Complex.I * (r:ℂ) * (v (x,w) : ℂ)) * f (r • w.val)) • b (x,w) := by
  have hn : ‖r • w.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere,mul_one]
  have hz : r • w.val ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr)
  have he : unit (r • w.val) = w := by
    apply Subtype.ext
    rw [Differentiate.unit_apply hz,hn,inv_smul_smul₀ hr.ne']
  rw [rayKernel,kernel,if_neg hz,he,hn]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem ray_exceptional (v : Seed) (b : Space × Sphere → E) (x : Space) {w : Sphere}
    (hw : w ∈ exceptional f) : ray v b f x w = 0 :=
  if_neg (not_lt.mpr (show rayMass f w = ⊤ from hw).ge)

theorem rayKernel_measurable (hv : Measurable v) (hb : Bounded b) (hf : Measurable f) :
    Measurable (fun z : (Space × Sphere) × ℝ => rayKernel v b f z.1.1 z.1.2 z.2) := by
  have hm : Measurable (fun z : (Space × Sphere) × ℝ => (z.1.1,z.2 • z.1.2.val)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.smul
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
  exact (measurable_snd.pow_const 2).smul ((Bounds.joint hv hb hf).comp hm)

theorem ray_measurable (hv : Measurable v) (hb : Bounded b) (hf : Measurable f) :
    Measurable (fun z : Space × Sphere => ray v b f z.1 z.2) :=
  Measurable.ite (measurableSet_lt ((rayMass_measurable hf).comp measurable_snd) measurable_const)
    (rayKernel_measurable hv hb hf).stronglyMeasurable.integral_prod_right'.measurable
    measurable_const

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_bound {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖b z‖ ≤ C)
    (v : Seed) (f : Space → ℂ) (x ξ : Space) :
    ‖kernel v b f x ξ‖ ≤ ‖f ξ‖ * C := by
  by_cases hz : ξ = 0
  · rw [kernel,if_pos hz,norm_zero]
    exact mul_nonneg (norm_nonneg _) hC
  rw [kernel,if_neg hz,norm_smul,norm_mul,mul_assoc Complex.I,← Complex.ofReal_mul,
    Complex.norm_exp_I_mul_ofReal,one_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem rayKernel_integrable (hv : Measurable v) (hb : Bounded b) (hf : Measurable f)
    (x : Space) {w : Sphere} (hw : rayMass f w < ⊤) :
    Integrable (rayKernel v b f x w) radial := by
  obtain ⟨C,hC,hb'⟩ := hb.bound
  have hm : Measurable (rayKernel v b f x w) :=
    (rayKernel_measurable hv hb hf).comp ((show Measurable (fun _ : ℝ => (x,w)) from
      measurable_const).prodMk measurable_id)
  have he : Integrable (fun r : ℝ => r^2 • f (r • w.val)) radial := by
    refine ⟨((measurable_id.pow_const (2:ℕ)).smul
      (hf.comp (measurable_id.smul measurable_const))).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [enorm_smul,Real.enorm_of_nonneg (sq_nonneg _),rayMass,weight] using hw
  refine (he.norm.mul_const C).mono' hm.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [rayKernel,norm_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_bound hC hb' v f x _) (norm_nonneg _)

theorem weighted_integrable (hv : Measurable v) (hb : Bounded b) (hf : Measurable f)
    (hi : Integrable f) (x : Space) :
    Integrable (fun z : ℝ × Sphere => rayKernel v b f x z.2 z.1) (radial.prod σ) := by
  obtain ⟨C,hC,hb'⟩ := hb.bound
  have hm : Measurable (kernel v b f x) :=
    (Bounds.joint hv hb hf).comp (measurable_const.prodMk measurable_id)
  have hk : Integrable (kernel v b f x) := by
    exact (hi.norm.mul_const C).mono' hm.aestronglyMeasurable
      (.of_forall (kernel_bound hC hb' v f x))
  have hw : Measurable (fun z : ℝ × Sphere => ((x,z.2),z.1)) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  refine ⟨((rayKernel_measurable hv hb hf).comp hw).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have ht := hasFiniteIntegral_iff_enorm.mp hk.2
  rw [lintegral_weight hm.enorm] at ht
  simpa only [rayKernel,enorm_smul,Real.enorm_of_nonneg (sq_nonneg _),weight] using ht

theorem ray_integrable (hv : Measurable v) (hb : Bounded b) (hf : Measurable f)
    (hi : Integrable f) (x : Space) : Integrable (ray v b f x) σ := by
  refine (weighted_integrable hv hb hf hi x).integral_prod_right.congr ?_
  filter_upwards [finite_rays hf hi] with w hw
  exact (if_pos hw).symm

theorem polar_eq (hv : Measurable v) (hb : Bounded b) (hf : Measurable f)
    (h : D) (he : f =ᵐ[volume] h.val) :
    polar v b f = Bounds.operator hv hb h := by
  have hi := (Bounds.integrable h).congr he.symm
  obtain ⟨hk,he'⟩ := Bounds.representative hv hb h he
  change _ = Bounds.integral v b h.val
  rw [← he']
  funext x
  apply congrArg (normalization • ·)
  have hw := weighted_integrable hv hb hf hi x
  refine Eq.trans (integral_congr_ae (g := fun w => ∫ r, rayKernel v b f x w r ∂radial)
    ((finite_rays hf hi).mono fun _ hm => if_pos hm)) ?_
  rw [← integral_prod_symm _ hw,integral_prod _ hw,integral_polar_three (hk x)]
  exact integral_congr_ae (.of_forall fun r => integral_smul (μ := σ)
    (r^2) (fun w : Sphere => kernel v b f x (r • w.val)))

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem ray_congr {w : Sphere}
    (he : (fun r : ℝ => f (r • w.val)) =ᵐ[radial] fun r => g (r • w.val))
    (v : Seed) (b : Space × Sphere → E) (x : Space) :
    ray v b f x w = ray v b g x w := by
  have hm : rayMass f w = rayMass g w := by
    refine lintegral_congr_ae ?_
    filter_upwards [he] with r hr
    simp only [weight,hr]
  rw [ray,ray,hm]
  split
  · apply integral_congr_ae
    filter_upwards [he] with r hr
    simp only [rayKernel,kernel,hr]
  · rfl

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem common_rays (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) :
    ∀ᵐ w ∂σ, ∀ (v : Seed) (b : Space × Sphere → E) (x : Space),
      ray v b f x w = ray v b g x w :=
  (ray_ae hf hg he).mono fun _ hw => ray_congr hw

end Curvature.Initial.ScalarAssembly
