import Curvature.FIO.Homogeneous.Riesz
import Curvature.Fourier.Normalization.Weak

/-!
# Extension from the compact smooth tests

Determine the absolute derivative by its three normalized gradient
components. The domain of the relation is closed by the exact
isometry estimate and hence contains the whole completion.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff Distributions
noncomputable section

namespace Curvature.FIO.Homogeneous
open Sobolev (L2Class axis l2_norm_sq l2_sq_integrable)
open Sobolev.Homogeneous (Test)
open Fourier.Normalization (frequency_partial)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {v : Dot} {f y : Scalar}

theorem radial_ae (hv : ⇑v.value =ᵐ[volume] ⇑f) :
    ∀ᵐ ξ ∂volume, ‖‖ξ‖ • frequency f ξ‖^2 = ∑ j, ‖frequency (component j v) ξ‖^2 := by
  filter_upwards [ae_all_iff.mpr (fun j => frequency_partial j (weak_of_value hv j))] with ξ h
  simp only [h,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),mul_pow,← Finset.sum_mul,← PiLp.norm_sq_eq_of_L2]

theorem radial_mem (hv : ⇑v.value =ᵐ[volume] ⇑f) :
    MemLp (fun ξ => ‖ξ‖ • frequency f ξ) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_norm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (frequency f)))).mpr ?_
  exact (integrable_finsetSum Finset.univ
    (fun j _ => l2_sq_integrable (frequency (component j v)))).congr (by filter_upwards [radial_ae hv] with ξ h using h.symm)

theorem related_of_radius (hv : ⇑v.value =ᵐ[volume] ⇑f)
    (hy : ⇑(frequency y) =ᵐ[volume] fun ξ => ‖ξ‖ • frequency f ξ) : Related v y := by
  intro j
  filter_upwards [frequency_partial j (weak_of_value hv j),hy] with ξ h₁ h₂
  rw [h₂,m_radius]
  exact h₁

theorem related_exists (hv : ⇑v.value =ᵐ[volume] ⇑f) :
    ∃ y, Related v y ∧ ⇑(frequency y) =ᵐ[volume] fun ξ => ‖ξ‖ • frequency f ξ := by
  have hh := radial_mem hv
  refine ⟨frequency.symm (hh.toLp _),?_⟩
  have he : ⇑(frequency (frequency.symm (hh.toLp _))) =ᵐ[volume]
      (fun ξ => ‖ξ‖ • frequency f ξ) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hh.coeFn_toLp
  exact ⟨related_of_radius hv he,he⟩

theorem domain_closed : IsClosed {v | ∃ y, Related v y} := by
  apply IsSeqClosed.isClosed
  intro V x hV hx
  choose Y hY using (show ∀ n : ℕ, ∃ y, Related (V n) y from hV)
  have hc : CauchySeq Y := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    exact ⟨N,fun m hm n hn => ((hY m).distance (hY n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,Related.limit hY hx hy⟩

theorem domain (v : Dot) : ∃ y, Related v y := by
  refine closure_minimal ?_ domain_closed (test_dense v)
  rintro _ ⟨φ,rfl⟩
  obtain ⟨y,hy,_⟩ := related_exists (test_value φ)
  exact ⟨y,hy⟩

def operator : Dot →ₗᵢ[ℂ] Scalar where
  toFun v := (domain v).choose
  map_add' u v := (domain _).choose_spec.unique
    ((domain u).choose_spec.add (domain v).choose_spec)
  map_smul' c v := (domain _).choose_spec.unique ((domain v).choose_spec.smul c)
  norm_map' v := (domain v).choose_spec.norm

theorem related (v : Dot) : Related v (operator v) := (domain v).choose_spec

theorem formula (hv : ⇑v.value =ᵐ[volume] ⇑f) :
    ⇑(frequency (operator v)) =ᵐ[volume] fun ξ => ‖ξ‖ • frequency f ξ := by
  obtain ⟨y,hy,h⟩ := related_exists hv
  rwa [(related v).unique hy]

theorem test_formula (φ : Test ℂ) :
    ⇑(frequency (operator (test φ))) =ᵐ[volume] fun ξ => ‖ξ‖ • frequency (testClass φ) ξ :=
  formula (test_value φ)

theorem uniqueness (D : Dot →ₗᵢ[ℂ] Scalar)
    (h : ∀ φ : Test ℂ, ⇑(frequency (D (test φ))) =ᵐ[volume]
      fun ξ => ‖ξ‖ • frequency (testClass φ) ξ) : D = operator := by
  apply LinearIsometry.ext
  exact congrFun (test_dense.equalizer D.continuous operator.continuous
    (funext fun φ => frequency.injective (Lp.ext ((h φ).trans (test_formula φ).symm))))

end Curvature.FIO.Homogeneous
