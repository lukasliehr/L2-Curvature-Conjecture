import Curvature.Weighted.Elliptic.Solution.Form

/-!
# Existence, uniqueness and bounds for the scalar energy equation

Lemma 16.23. The coercivity constant is one, even when the
nonnegative potential vanishes identically. The solution uses the
same atlas constants as the homogeneous energy estimates.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Green (pair covectorLength)
open Hilbert
open Hilbert.ManifoldEnergy (covector tests)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {V f : M → ℝ}

theorem solution_continuous (hV : A.EnergySource V) (hf : A.EnergySource f) (b : A.Energy) :
    Continuous (fun z : A.Energy =>
      (∫ p, pair g (covector b) (covector z) p ∂A.μ) +
      (∫ p, V p * b.value p * z.value p ∂A.μ)) ∧
    Continuous (fun z : A.Energy => ∫ p, f p * z.value p ∂A.μ) :=
  ⟨(A.form hV b).continuous.congr (A.form_apply hV b),(A.rhs hf).continuous⟩

variable (hV : A.EnergySource V) (hv : ∀ᵐ p ∂A.μ, 0 ≤ V p)

include hv in
theorem energy_solution (hV : A.EnergySource V) (hf : A.EnergySource f) :
    ∃! b : A.Energy, A.EnergySolution V f b := by
  obtain ⟨_,hs,_,_,_,_⟩ := coercive_inverse (A.bilinear hV) (A.bilinear_bound hV)
    zero_lt_one (A.coercive hV hv)
  obtain ⟨b,hb,hu⟩ := hs (A.rhs hf)
  refine ⟨b,(A.solution_iff hV hv hf b).mpr (ContinuousLinearMap.ext hb),fun z hz => ?_⟩
  have he := (A.solution_iff hV hv hf z).mp hz
  exact hu z (fun t => DFunLike.congr_fun he t)

theorem solution_bounds {b : A.Energy} (hb : A.EnergySolution V f b) :
    ‖b‖ ≤ A.Hg * A.sourceSize f ∧ ‖b.value‖ ≤ A.Sg * A.Hg * A.sourceSize f := by
  have hv := hb.nonneg
  have hh : ‖b‖ ≤ A.Hg * A.sourceSize f := by
    rcases (norm_nonneg b).eq_or_lt with hz | hp
    · rw [← hz]
      exact mul_nonneg (zero_le_one.trans A.Hg_one) (A.sourceSize_nonneg f)
    apply le_of_mul_le_mul_right _ hp
    have hc := A.coercive hb.potential hv b
    rw [one_mul,sq] at hc
    have he := (A.solution_iff hb.potential hv hb.source b).mp hb
    change _ ≤ A.form hb.potential b b at hc
    rw [he] at hc
    exact hc.trans ((le_abs_self _).trans (A.rhs_bound hb.source b))
  exact ⟨hh,b.sobolev.trans ((mul_le_mul_of_nonneg_left hh A.Sg_pos.le).trans_eq (by ring))⟩

def solve (hV : A.EnergySource V) (hv : ∀ᵐ p ∂A.μ, 0 ≤ V p) (hf : A.EnergySource f) :
    A.Energy := Classical.choose (A.energy_solution hv hV hf).exists

theorem solve_spec (hf : A.EnergySource f) : A.EnergySolution V f (A.solve hV hv hf) :=
  Classical.choose_spec (A.energy_solution hv hV hf).exists

theorem solve_unique (hf : A.EnergySource f) {b : A.Energy} (hb : A.EnergySolution V f b) :
    b = A.solve hV hv hf :=
  (A.energy_solution hv hV hf).unique hb (A.solve_spec hV hv hf)

theorem solve_bounds (hf : A.EnergySource f) :
    ‖A.solve hV hv hf‖ ≤ A.Hg * A.sourceSize f ∧
      ‖(A.solve hV hv hf).value‖ ≤ A.Sg * A.Hg * A.sourceSize f :=
  A.solution_bounds (A.solve_spec hV hv hf)

theorem solve_linear {f₁ f₂ : M → ℝ} (hf₁ : A.EnergySource f₁) (hf₂ : A.EnergySource f₂)
    (hf : A.EnergySource f) (a b : ℝ) (he : f =ᵐ[A.μ] a • f₁ + b • f₂) :
    A.solve hV hv hf = a • A.solve hV hv hf₁ + b • A.solve hV hv hf₂ := by
  symm
  apply A.solve_unique hV hv hf
  apply (A.solution_iff hV hv hf _).mpr
  rw [map_add,map_smul,map_smul,(A.solution_iff hV hv hf₁ _).mp (A.solve_spec hV hv hf₁),
    (A.solution_iff hV hv hf₂ _).mp (A.solve_spec hV hv hf₂)]
  ext z
  change a * A.rhs hf₁ z + b * A.rhs hf₂ z = A.rhs hf z
  simp only [A.rhs_apply]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((A.forcing_integrable hf₁ z).const_mul a) ((A.forcing_integrable hf₂ z).const_mul b)]
  refine integral_congr_ae ?_
  filter_upwards [he] with p hp
  rw [hp,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end Curvature.Weighted.Elliptic.AtlasData
