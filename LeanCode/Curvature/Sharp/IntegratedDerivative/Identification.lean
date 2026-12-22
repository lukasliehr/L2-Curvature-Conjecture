import Curvature.Sharp.DerivativeEnvelope

/-!
# Identifying the unprojected integral

The L¹-valued Bochner integral agrees with the ray primitive. Test
against set integrals over sets of finite measure and apply Fubini.
The spatial exceptional set in the equality of representatives may
depend on the time, while the statement holds at every time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.IntegratedDerivative

open Fourier.ProductL2 (slice slice_mem coe_slice)
open Fourier.TimeSlices (length interval_eq)
open ProductEnvelope (Plane multiply multiply_ae)

variable {T t : ℝ} (u w : Energy T ℂ)

def test (A : Set X) : L1Class ℂ →L[ℝ] ℂ where
  toFun f := ∫ x in A, f x
  map_add' f g := by
    refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))).trans ?_
    exact integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn
  map_smul' c f := by
    refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans ?_
    exact integral_smul c _
  cont := continuous_setIntegral A

theorem integrate_L1 {μ : Measure ℝ} [SigmaFinite μ] {a : ℝ × X → ℂ}
    {f : ℝ → L1Class ℂ} (ha : Integrable a (μ.prod volume)) (hf : Integrable f μ)
    (he : ∀ᵐ s ∂μ, (fun x => a (s,x)) =ᵐ[volume] f s) :
    ⇑(∫ s, f s ∂μ) =ᵐ[volume] fun x => ∫ s, a (s,x) ∂μ := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ => ha.integral_prod_right.integrableOn) ?_
  intro A _ _
  refine ((test A).integral_comp_comm hf).symm.trans ?_
  refine Eq.trans (integral_congr_ae ?_) (integral_integral_swap
    (f := fun s x => a (s,x)) (ha.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)))
  filter_upwards [he] with s hs
  exact integral_congr_ae (ae_restrict_of_ae hs.symm)

def source (s : ℝ) : L1Class ℂ := multiply (slice volume u.dt s) (w.value s)

theorem integrable_source : Integrable (source u w) (time T) :=
  memLp_one_iff_integrable.mp (multiply.memLp_of_bilin 1 u.dt_slice_mem w.value_mem)

theorem integrable_joint : Integrable (u.dt * w.v) (slab T) :=
  u.dt_mem.integrable_mul w.v_mem

theorem source_ae :
    ∀ᵐ s ∂time T, (fun x => (u.dt * w.v) (s,x)) =ᵐ[volume] source u w s := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  filter_upwards [slice_mem u.dt_measurable u.dt_mem,w.value_joint] with s hs hw
  exact ((coe_slice hs).mul hw).symm.trans (multiply_ae _ _).symm

def G (t : ℝ) : L1Class ℂ := ∫ s in (0:ℝ)..t, source u w s

theorem G_continuous : ContinuousOn (G u w) (Icc 0 T) := by
  have hi := integrable_source u w
  rw [time_open] at hi
  exact Fourier.TimeSlices.primitive_continuous u.pos.le hi

theorem time_le (ht : t ∈ Icc 0 T) : time t ≤ time T :=
  Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2)

theorem G_ae (ht : t ∈ Icc 0 T) :
    ⇑(G u w t) =ᵐ[volume] fun x => primitive T (u.dt * w.v) (t,x) := by
  rw [G,interval_eq ht.1,← time_open]
  have h := integrate_L1
    ((integrable_joint u w).mono_measure (Measure.prod_mono (time_le ht) le_rfl))
    ((integrable_source u w).mono_measure (time_le ht))
    (ae_mono (time_le ht) (source_ae u w))
  refine h.trans ?_
  have hm : eLpNorm (majorant T (u.dt * w.v)) 1 volume < ⊤ :=
    (majorant_one T (u.dt_measurable.mul w.v_measurable)).trans_lt
      (memLp_one_iff_integrable.mpr (integrable_joint u w)).2
  filter_upwards [inner_finite le_rfl (measurable_majorant T
    (u.dt_measurable.mul w.v_measurable)) hm] with x hx
  exact (primitive_eq_volume ht hx).symm

end Curvature.Sharp.IntegratedDerivative
