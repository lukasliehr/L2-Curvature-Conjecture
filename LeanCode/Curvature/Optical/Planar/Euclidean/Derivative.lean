import Curvature.Optical.Planar.Euclidean.Coefficients

/-!
# Integrated derivative products of real and complex lists

Coordinate projection of each slab energy input contracts the
derivative and trace terms together. The common set of integrable
rays and the continuous time sections are furnished by assembly.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff Energy RealEnergy primitive complexBasis)
open Sharp.IntegratedDerivative (cost)

variable {T : ℝ} (C : Cutoff) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V W E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup E]

section Complex
variable [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ V) (d : OrthonormalBasis κ ℂ W)
    (β : V →L[ℂ] W →L[ℂ] E) (u : Energy T V) (w : Energy T W)
attribute [local instance] Energy.complete

theorem derivative_components (i : ι) (j : κ) :
    Scalar C T ((u.component b i).dt * (w.component d j).v)
      (ENNReal.ofReal cost * ENNReal.ofReal u.E * ENNReal.ofReal w.E) :=
  (scalar_derivative C _ _).mono (mul_le_mul'
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (u.component_bound b i)) _)
    (ENNReal.ofReal_le_ofReal (w.component_bound d j)))

theorem complex_derivative :
    let F := fun z => β (u.dt z) (w.v z)
    Output T F ∧ Bands.fourier C ⊤ T (primitive T F) ≤
      ENNReal.ofReal (mass b d β * cost) * Bands.complexEnergy T u.v *
        Bands.complexEnergy T w.v := by
  intro F
  have he (v : Energy T V) : Bands.complexEnergy T v.v = ENNReal.ofReal v.E :=
    Bands.complexEnergy_of_ae (w := v) .rfl
  rw [he,Bands.complexEnergy_of_ae (w := w) .rfl,
    ENNReal.ofReal_mul (mass_nonneg b d β),mass_eq,mul_assoc,mul_assoc,← mul_assoc (ENNReal.ofReal cost)]
  exact assemble u.pos (coeff b d β)
    (fun ij => derivative_components C b d u w ij.1 ij.2)
    (fun z => bilinear b d β (u.dt z) (w.v z))

end Complex

section Real
variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ V) (d : OrthonormalBasis κ ℝ W)
    (β : V →L[ℝ] W →L[ℝ] E) (u : RealEnergy T V) (w : RealEnergy T W)

theorem real_derivative :
    let F := fun z => β (u.dt z) (w.v z)
    Output T F ∧ Bands.realFourier C ⊤ T (primitive T F) ≤
      ENNReal.ofReal (mass b d β * cost) * Sharp.Euclidean.energy T u.v *
        Sharp.Euclidean.energy T w.v := by
  intro F
  rw [Sharp.Euclidean.energy_of_ae (u := u) .rfl,Sharp.Euclidean.energy_of_ae (u := w) .rfl,
    u.size_complex,w.size_complex,ENNReal.ofReal_mul (mass_nonneg b d β),mass_eq,
    mul_assoc,mul_assoc,← mul_assoc (ENNReal.ofReal cost)]
  exact assemble_real u.pos (coeff b d β)
    (fun ij => derivative_components C (complexBasis b) (complexBasis d)
      u.complex w.complex ij.1 ij.2)
    (fun z => bilinear_embed b d β (u.dt z) (w.v z))

end Real
end Curvature.Optical.Planar.Euclidean
