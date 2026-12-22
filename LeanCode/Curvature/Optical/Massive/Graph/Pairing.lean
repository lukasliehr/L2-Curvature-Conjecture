import Curvature.Optical.Massive.Graph.Pivot
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compact area tests for a chart distribution

For `st:fd110-1:graph`, expand the first entry of the area pairing
in a fixed orthonormal basis. The density times each conjugate
component is a genuine smooth compact scalar test. Consequently
pairing against a fixed member of the core is continuous for the
pointwise topology on chart distributions.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η : ℝ} {D : Block W} {P : Small C₀ h η}

local notation "V" => Area P.toPlane W

namespace Pairing

variable (P) {u : X → W} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u)

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
def test (b : W) : Test 2 ℂ :=
  ⟨fun x => (P.J x : ℂ) * ⟪u x,b⟫_ℂ,
    (Complex.ofRealCLM.contDiff.comp P.toPlane.density_smooth).mul (hu.inner ℂ contDiff_const),
    (hk.comp_left (g := fun w => ⟪w,b⟫_ℂ) (inner_zero_left _)).mul_left,Set.subset_univ _⟩

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
omit [IsScalarTower ℝ ℂ W] in
theorem test_apply (b : W) (x : X) : test P hu hk b x = (P.J x : ℂ) * ⟪u x,b⟫_ℂ := rfl

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ W)

def pair (z : Space 2 ℂ W) := ∑ i, ⟪e i,z.val (test P hu hk (e i))⟫_ℂ

omit [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem pair_continuous : Continuous (pair P hu hk e) :=
  continuous_finsetSum _ fun _ _ => continuous_const.inner (continuous_eval _)

omit [FiniteDimensional ℂ W] in
theorem pair_area {f : Area P.toPlane W} (hf : ⇑f =ᵐ[P.area] u) (z : V) :
    pair P hu hk e (L1Loc.injection (localClass P.leaf z)) = ⟪f,z⟫_ℂ := by
  let v := localClass P.leaf z
  let F (i : ι) (x : X) := test P hu hk (e i) x • v.repr x
  have hi (i : ι) : Integrable (F i) :=
    v.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (test P hu hk (e i)).continuous (test P hu hk (e i)).hasCompactSupport
  have he (i : ι) : ⟪e i,(L1Loc.injection v).val (test P hu hk (e i))⟫_ℂ =
      ∫ x, ⟪e i,F i x⟫_ℂ := by
    rw [L1Loc.injection_apply,integral_inner (hi i)]
  change (∑ i, ⟪e i,(L1Loc.injection v).val (test P hu hk (e i))⟫_ℂ) = _
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_inner (e i)),L2.inner_def]
  change _ = ∫ x, ⟪f x,z x⟫_ℂ ∂(volume : Measure X).withDensity
    (fun x => ENNReal.ofReal (P.J x))
  rw [integral_withDensity_eq_integral_toReal_smul
    P.toPlane.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [P.plane.ae_iff.mp hf,localClass_ae P.leaf z] with x hx hz
  change v.repr x = z x at hz
  simp only [F,hz,test_apply,inner_smul_right,mul_assoc,← Finset.mul_sum,e.sum_inner_mul_inner,
    hx,ENNReal.toReal_ofReal (P.toPlane.density_pos x).le,Complex.real_smul]

end Pairing
end Curvature.Optical.Massive.Graph
