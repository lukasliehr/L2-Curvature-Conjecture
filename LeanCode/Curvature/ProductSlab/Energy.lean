import Curvature.Atoms.Deformation
import Curvature.ProductSlab.Compact
import Curvature.ProductSlab.Cut
import Curvature.TransportCap.Squares

/-!
# The energy of a test on the slices of a cut

For `st:fd156-1:cap-balance`. The energy density `Q(T,T)` is `½(|df|² + |Tf|²)`. By the
deformation entries and the vanishing trace of k the bulk density `F Tf + ½ Q^{αγ} π_{αγ}` is
`F Tf - ∑ (e_if) k_{ji} e_jf - ∑ a_i (e_if) Tf`. For tests both densities are continuous with
compact support, so the energies are finite and continuous in time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test differentialSupport stress bulk contraction deformation full)
open Optical.NormalizedPhase.Interval
open TransportCap (square_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Density

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) (f : M → ℝ) (p : M)

/-- The energy density `½(|df|² + |Tf|²)`. -/
def energyForm : ℝ := (1/2) * (C.T f p ^ 2 + arraySq (C.d f p))

/-- The bulk density `F Tf - ∑ (e_if) k_{ji} e_jf - ∑ a_i (e_if) Tf` with `F = □f`. -/
def workForm : ℝ := C.box f p * C.T f p - ∑ i, ∑ j, C.d f p i * C.k j i p * C.d f p j -
  ∑ i, C.a i p * C.d f p i * C.T f p

theorem energyForm_nonneg : 0 ≤ energyForm C f p :=
  mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (arraySq_nonneg _))

/-- The bulk density of the energy balance in the adapted maximal frame. -/
theorem bulk_eq : bulk C f p = workForm C f p := by
  have h₀ (i : Fin 3) : stress (g := g) f p (C.e 0 p) (C.e i.succ p) = C.T f p * C.d f p i := by
    rw [Atoms.stress_entry,C.gram,if_neg (Fin.succ_ne_zero i).symm,mul_zero,zero_mul,sub_zero]
    rfl
  have h₁ (i : Fin 3) : stress (g := g) f p (C.e i.succ p) (C.e 0 p) = C.T f p * C.d f p i := by
    rw [Atoms.stress_entry,C.gram,if_neg (Fin.succ_ne_zero i),mul_zero,zero_mul,sub_zero,mul_comm]
    rfl
  have h₂ (i j : Fin 3) : stress (g := g) f p (C.e i.succ p) (C.e j.succ p) =
      C.d f p i * C.d f p j - (1/2) * (if i = j then 1 else 0) *
        ∑ μ, Connection.sign μ * full C f p μ ^ 2 := by
    rw [Atoms.stress_entry,C.gram]
    simp only [Fin.succ_inj,Connection.sign_succ]
    rfl
  have ha (i : Fin 3) : (lapse I g t p)⁻¹ * C.d (lapse I g t) p i = C.a i p :=
    ((C.acceleration_log i p).trans
      (C.lapse_smooth.log_deriv p (lapse_pos (C.timelike p)) _)).symm
  set X := ∑ μ, Connection.sign μ * full C f p μ ^ 2
  have hs : ∑ i : Fin 3, ∑ j : Fin 3, (C.d f p i * C.d f p j -
      (1/2) * (if i = j then 1 else 0) * X) * (-2 * C.k i j p) =
        -2 * ∑ i, ∑ j, C.d f p i * C.k j i p * C.d f p j := by
    have h (i : Fin 3) : ∑ j : Fin 3, (C.d f p i * C.d f p j -
        (1/2) * (if i = j then 1 else 0) * X) * (-2 * C.k i j p) =
          -2 * ∑ j, C.d f p i * C.k j i p * C.d f p j + X * C.k i i p := by
      have he (j : Fin 3) : (C.d f p i * C.d f p j - (1/2) * (if i = j then 1 else 0) * X) *
          (-2 * C.k i j p) = -2 * (C.d f p i * C.k j i p * C.d f p j) +
            if i = j then X * C.k i j p else 0 := by
        rw [C.k_symm j i p]
        split_ifs <;> ring
      simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
        Finset.mul_sum]
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,C.trace_zero,mul_zero,add_zero]
  have hc : contraction C f p = -2 * ∑ i, C.a i p * C.d f p i * C.T f p +
      -2 * ∑ i, ∑ j, C.d f p i * C.k j i p * C.d f p j := by
    have hr (i : Fin 3) : ∑ k : Fin 4, Connection.sign i.succ * Connection.sign k *
        stress (g := g) f p (C.e i.succ p) (C.e k p) * deformation C p (C.e i.succ p) (C.e k p) =
          -(C.T f p * C.d f p i) * C.a i p + ∑ j : Fin 3, (C.d f p i * C.d f p j -
            (1/2) * (if i = j then 1 else 0) * X) * (-2 * C.k i j p) := by
      rw [Fin.sum_univ_succ]
      simp only [Connection.sign_zero,Connection.sign_succ,Atoms.deformation_spatial,
        (Atoms.deformation_time C p _).2,h₁,h₂,ha,one_mul]
      ring
    rw [contraction,Fin.sum_univ_succ,Finset.sum_congr rfl fun i _ => hr i,
      Finset.sum_add_distrib,hs,Fin.sum_univ_succ]
    simp only [Connection.sign_zero,Connection.sign_succ,Atoms.deformation_zero,
      (Atoms.deformation_time C p _).1,h₀,ha,mul_zero,zero_add]
    rw [← add_assoc,← Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [bulk,hc,workForm]
  ring

theorem stress_form : stress (g := g) f p (C.e 0 p) (C.e 0 p) = energyForm C f p :=
  Atoms.stress_time C f p

theorem energyForm_smooth (hf : SmoothScalar I f) : SmoothScalar I (energyForm C f) :=
  (SmoothScalar.constant _).mul ((smooth_square (smooth_T C hf)).add
    (SmoothScalar.sum _ fun i => smooth_square (smooth_d C hf i)))

theorem workForm_smooth (hf : SmoothScalar I f) : SmoothScalar I (workForm C f) := by
  rw [← funext (bulk_eq C f)]
  exact Atoms.smooth_bulk C hf

variable {f p}

theorem energyForm_zero (hp : p ∉ differentialSupport I f) : energyForm C f p = 0 := by
  simp [energyForm,d_eq_zero C hp,T_eq_zero C hp,arraySq]

theorem workForm_zero (hp : p ∉ differentialSupport I f) : workForm C f p = 0 := by
  simp [workForm,d_eq_zero C hp,T_eq_zero C hp]

end Density

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S) (f : W.J × Space → ℝ)

/-- The energy `E(t) = ½(‖df(t)‖₂² + ‖Tf(t)‖₂²)` of a slice. -/
def energy (r : W.J) : ℝ≥0∞ := (1/2) *
  (D.norm W 2 (gradLen (D.setting W) f) r ^ 2 + D.norm W 2 (timeLen (D.setting W) f) r ^ 2)

/-- The integral `B = ∫ |B_f| dV`. -/
def work : ℝ≥0∞ := ∫⁻ q, ‖workForm (D.setting W) f q‖ₑ ∂D.vol W

/-- The energy is the integral of the density `Q(T,T)`. -/
theorem energy_lintegral {f : W.J × Space → ℝ} (hf : SmoothScalar A f) (r : W.J) :
    D.energy W f r = ∫⁻ x, ENNReal.ofReal (energyForm (D.setting W) f (r,x)) ∂D.μ (D.time W r) := by
  have hc : Continuous fun x : Space => (r,x) := continuous_const.prodMk continuous_id
  have h₁ (x : Space) : ‖gradLen (D.setting W) f (r,x)‖ₑ ^ 2 =
      ENNReal.ofReal (arraySq ((D.setting W).d f (r,x))) := by
    rw [← ofReal_norm,Real.norm_of_nonneg (gradLen_nonneg _ _ _),
      ← ENNReal.ofReal_pow (gradLen_nonneg _ _ _),gradLen,Real.sq_sqrt (arraySq_nonneg _)]
  have h₂ (x : Space) : ‖timeLen (D.setting W) f (r,x)‖ₑ ^ 2 =
      ENNReal.ofReal ((D.setting W).T f (r,x) ^ 2) := by
    rw [← ofReal_norm,Real.norm_of_nonneg (timeLen_nonneg _ _ _),
      ← ENNReal.ofReal_pow (timeLen_nonneg _ _ _),timeLen,sq_abs]
  have hm : Measurable fun x : Space => ENNReal.ofReal ((D.setting W).T f (r,x) ^ 2) :=
    (((scalar_continuous (smooth_T _ hf)).comp hc).pow 2).measurable.ennreal_ofReal
  have hh : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  rw [energy,norm,norm,square_norm,square_norm,lintegral_congr h₁,lintegral_congr h₂,add_comm,
    ← lintegral_add_left hm,hh,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (arraySq_nonneg _),← ENNReal.ofReal_mul (by norm_num)]
  rfl

end Framed

section Test

variable {S : ℝ} (D : Framed S) (W : Window S) {f : W.J × Space → ℝ} (hf : Test A f)
include hf

/-- The densities of a test vanish outside a cylinder. -/
theorem test_cylinder : ∃ R, ∀ q, q ∉ cylinder W R → q ∉ differentialSupport A f := by
  obtain ⟨R,hR⟩ := exists_cylinder hf.compact
  exact ⟨R,fun q hq h => hq (hR h)⟩

namespace Framed

/-- The energy as a real integral. -/
theorem energy_eq (r : W.J) : D.energy W f r =
    ENNReal.ofReal (∫ x, energyForm (D.setting W) f (r,x) ∂D.μ (D.time W r)) := by
  obtain ⟨R,hR⟩ := test_cylinder W hf
  rw [D.energy_lintegral W hf.smooth,ofReal_integral_eq_lintegral_ofReal
    (D.slice_integrable W (scalar_continuous (energyForm_smooth _ _ hf.smooth))
      (fun q hq => energyForm_zero _ (hR q hq)) r) (.of_forall fun x => energyForm_nonneg _ _ _)]

theorem energy_finite (r : W.J) : D.energy W f r < ⊤ := by
  rw [D.energy_eq W hf]
  exact ENNReal.ofReal_lt_top

theorem energy_continuous : Continuous (D.energy W f) := by
  obtain ⟨R,hR⟩ := test_cylinder W hf
  rw [funext (D.energy_eq W hf)]
  exact ENNReal.continuous_ofReal.comp (D.slice_integral_continuous W
    (scalar_continuous (energyForm_smooth _ _ hf.smooth)) fun q hq => energyForm_zero _ (hR q hq))

theorem work_integrable : Integrable (workForm (D.setting W) f) (D.vol W) := by
  obtain ⟨R,hR⟩ := test_cylinder W hf
  exact D.total_integrable W (fun q hq => workForm_zero _ (hR q hq))
    (scalar_continuous (workForm_smooth _ _ hf.smooth))

theorem work_finite : D.work W f < ⊤ := (D.work_integrable W hf).2

end Framed
end Test
end Curvature.ProductSlab
