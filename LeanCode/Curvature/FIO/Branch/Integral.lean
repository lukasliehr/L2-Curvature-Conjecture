import Curvature.FIO.Branch.Smooth

/-!
# Scalar branch integrals on bounded frequency inputs

Definition 26.2 (`st:fio-b:homogeneous-setting`), item (5).
The common submodule allows frequencies all the way to zero.
Every fixed spatial point gives the same absolute integral for
every representative. The flat representative uses the inverse
of the angular-frequency transform.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Real
noncomputable section

namespace Curvature.FIO.Branch.Data
open Curvature.Initial
open Initial.Bounds (D)
open Initial.Differentiate (unit unit_measurable normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative representative_apply)

variable (d : Data) (σ : Sign) (N : Scale)

theorem measurable_Φ : Measurable (fun z : X × X => d.Φ σ N z.1 z.2) := by
  have he : Measurable (fun z : X × X => ⟪z.1,z.2⟫) :=
    (continuous_fst.inner continuous_snd).measurable
  have hp := (d.smooth σ).continuous.measurable.comp
    (measurable_fst.prodMk (unit_measurable.comp measurable_snd))
  exact he.add (((d.smooth_τ N).continuous.measurable.comp measurable_snd).mul
    ((measurable_snd.norm.mul hp).sub he))

def kernel (f : X → ℂ) (x ξ : X) :=
  if ξ = 0 then 0 else e (d.Φ σ N x ξ) * f ξ

theorem kernel_measurable {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun z : X × X => d.kernel σ N f z.1 z.2) :=
  Measurable.ite ((measurableSet_singleton (0:X)).preimage measurable_snd) measurable_const
    (((Complex.measurable_ofReal.comp (d.measurable_Φ σ N)).mul
      measurable_const).cexp.mul (hf.comp measurable_snd))

theorem kernel_bound (f : X → ℂ) (x ξ : X) :
    ‖d.kernel σ N f x ξ‖ ≤ ‖f ξ‖ := by
  by_cases h : ξ = 0
  · rw [kernel,if_pos h,norm_zero]
    exact norm_nonneg _
  rw [kernel,if_neg h,norm_mul,e,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem kernel_integrable (f : D) (x : X) :
    Integrable (d.kernel σ N f.val x) volume := by
  have hm : Measurable (d.kernel σ N f.val x) :=
    (d.kernel_measurable σ N (Lp.stronglyMeasurable f.val).measurable).comp
      (measurable_const.prodMk measurable_id)
  exact (Bounds.integrable f).norm.mono' hm.aestronglyMeasurable
    (.of_forall (d.kernel_bound σ N f.val x))

theorem kernel_congr {f g : X → ℂ} (he : f =ᵐ[volume] g) (x : X) :
    d.kernel σ N f x =ᵐ[volume] d.kernel σ N g x :=
  he.mono fun _ h => by simp only [kernel,h]

def M : D →ₗ[ℂ] (X → ℂ) where
  toFun f x := normalization • ∫ ξ, d.kernel σ N f.val x ξ
  map_add' f g := by
    funext x
    change normalization • (∫ ξ, d.kernel σ N (f+g).val x ξ) =
      normalization • (∫ ξ, d.kernel σ N f.val x ξ) + normalization • (∫ ξ, d.kernel σ N g.val x ξ)
    rw [← smul_add,← integral_add (d.kernel_integrable σ N f x) (d.kernel_integrable σ N g x)]
    apply congrArg (normalization • ·)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f.val g.val] with ξ he
    change (f+g).val ξ = _ at he
    by_cases hz : ξ = 0 <;> simp only [kernel,hz,he,if_true,if_false,Pi.add_apply,add_zero,mul_add]
  map_smul' c f := by
    funext x
    change normalization • (∫ ξ, d.kernel σ N (c • f).val x ξ) =
      c • normalization • (∫ ξ, d.kernel σ N f.val x ξ)
    rw [smul_comm c normalization,← integral_smul c]
    apply congrArg (normalization • ·)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f.val] with ξ he
    change (c • f).val ξ = _ at he
    by_cases hz : ξ = 0
    · simp [kernel,hz]
    simp only [kernel,if_neg hz,he,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem M_representative (f : D) {u : X → ℂ} (hu : u =ᵐ[volume] f.val) (x : X) :
    Integrable (d.kernel σ N u x) volume ∧
      d.M σ N f x = normalization • ∫ ξ, d.kernel σ N u x ξ :=
  ⟨(d.kernel_integrable σ N f x).congr (d.kernel_congr σ N hu.symm x),
    congrArg (normalization • ·) (integral_congr_ae (d.kernel_congr σ N hu.symm x))⟩

theorem M_apply (f : D) (x : X) :
    d.M σ N f x = normalization • ∫ ξ, e (d.Φ σ N x ξ) * f.val ξ := by
  change normalization • (∫ ξ, d.kernel σ N f.val x ξ) = _
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure X) 0] with ξ hξ
  exact if_neg hξ

theorem M_test (u : Inversion.S₀) (x : X) :
    d.M σ N (Bounds.tests u) x = normalization • ∫ ξ, d.kernel σ N u.val x ξ :=
  (d.M_representative σ N (Bounds.tests u) (Inversion.S₀.value_ae u).symm x).2

theorem M_continuous (f : D) : Continuous (d.M σ N f) := by
  have hc (ξ : X) : Continuous (fun x => d.kernel σ N f.val x ξ) := by
    by_cases h : ξ = 0
    · simp only [kernel,if_pos h]
      exact continuous_const
    simp only [kernel,if_neg h,e]
    exact (((Complex.continuous_ofReal.comp (d.smooth_x σ N ξ).continuous).mul
      continuous_const).cexp).mul continuous_const
  exact (continuous_of_dominated (F := d.kernel σ N f.val)
    (fun x => (d.kernel_integrable σ N f x).1)
    (fun x => .of_forall (d.kernel_bound σ N f.val x))
    (Bounds.integrable f).norm (.of_forall hc)).const_smul normalization

theorem M_exterior (f : D) {x : X} (hx : x ∉ d.K) :
    d.M σ N f x = representative 1 (⇑f.val) x := by
  rw [M_apply,representative_apply,normalization,Nat.cast_ofNat]
  simp only [d.Φ_exterior σ N hx,e,one_mul,smul_eq_mul]

theorem M_uncut (f : D) :
    d.M σ ⊤ f = Initial.Bounds.integral (d.p σ) (fun _ => (1:ℂ)) f.val := by
  funext x
  rw [Bounds.scalar,Initial.Differentiate.T]
  change normalization • (∫ ξ, d.kernel σ ⊤ f.val x ξ) = _
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  refine .of_forall fun ξ => ?_
  simp only [kernel,Φ_top,φ,homogeneous,e,Initial.Differentiate.integrand,
    Complex.ofReal_mul,mul_one,mul_assoc,mul_comm Complex.I]

end Curvature.FIO.Branch.Data
