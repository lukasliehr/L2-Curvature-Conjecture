import Curvature.Optical.Bootstrap.GraphSource.Continuous
import Curvature.Optical.Massive.Correction.Bilinear.Read

/-!
# Unweighted incoming flux and the source pair

For `st:fd113-1:graph-source` first remove both positive densities
from the actual flux estimate. Orthonormal frame components have
exactly their geometric lengths. The lapse in the source pair
is bounded by one on the entire slab.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open CutTrace (betaBar sigma)
open Massive.Correction.Bilinear (read_list norm_read)

def fluxCost (K₀ : ℝ) := √K₀ * √2 * K₀

theorem unweight {V : Type*} [NormedAddCommGroup V] {f : PlaneEvent → V}
    (hf : eLpNorm f 2 (A.B.measure A.z) ≤ ENNReal.ofReal (K₀*η)) :
    eLpNorm f 2 (slab s) ≤ ENNReal.ofReal (fluxCost K₀ * η) := by
  have hj : ∀ᵐ z ∂slab s, K₀⁻¹ ≤ A.setting.J z ∧ A.setting.J z ≤ K₀ :=
    (RaySup.mem_strip s).mono fun _ hz => A.density hz
  have hn : ∀ᵐ z ∂A.B.areaSlab A.z, (2:ℝ)⁻¹ ≤ A.setting.n z ∧ A.setting.n z ≤ 2 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [RaySup.mem_strip s] with z hz
    have hh := A.B.lapse _ (A.setting.mem hz).1
    rw [← one_div (2:ℝ)]
    exact ⟨hh.1,hh.2.trans one_le_two⟩
  have h₁ := (Sharp.Frame.norm_bounds (zero_lt_one.trans_le A.input.one) hj f 2).2
  have h₂ := (Sharp.Frame.norm_bounds (by norm_num : (0:ℝ) < 2) hn f 2).2
  rw [ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow] at h₁ h₂
  refine h₁.trans ((mul_le_mul_right (h₂.trans (mul_le_mul_right hf _)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp only [fluxCost,mul_assoc]

theorem incoming_length {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    ‖incoming A z‖ = A.setting.length (A.B.betaBar A.z) z := by
  rw [A.setting.list_length _ hz,← norm_read]
  have he (i : Fin 2) :
      Massive.Correction.Bilinear.read (A.setting.list (A.B.betaBar A.z) z) i =
        betaBar A.setting i z := by
    rw [read_list,CutTrace.first,A.B.betaBar_apply]
    rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,incoming_eq]
  change ‖(0 : ScalarPair)‖^2 + ‖(WithLp.toLp 2 fun i => (betaBar A.setting i z : ℂ) : Covector)‖^2 = _
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [he]; exact congrArg (· ^ (2:ℕ)) (Complex.norm_real _)

theorem incoming_bulk : eLpNorm (incoming A) 2 (slab s) ≤ ENNReal.ofReal (fluxCost K₀ * η) := by
  have hh : eLpNorm (A.setting.length (A.B.betaBar A.z)) 2 (A.B.measure A.z) ≤
      ENNReal.ofReal (K₀*η) := le_add_self.trans A.bounds.flux
  refine (eLpNorm_mono_ae ?_).trans (unweight A hh)
  filter_upwards [RaySup.mem_strip s] with z hz
  rw [incoming_length A hz,Real.norm_eq_abs]
  exact le_abs_self _

theorem datum_sq {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    ‖datum A z‖ₑ ^ 2 ≤ ‖A.setting.ρ z‖ₑ ^ 2 + ‖sigma A.setting z‖ₑ ^ 2 := by
  have hn : ‖A.setting.n z‖ ≤ 1 :=
    (Real.norm_of_nonneg (A.setting.P.n_pos (A.setting.on_face hz)).le).trans_le
      (A.B.lapse _ (A.setting.mem hz).1).2
  have hs (x : ℝ) : ‖A.setting.n z * x‖ ^ 2 ≤ ‖x‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_mul _ _).trans_le
      (mul_le_of_le_one_left (norm_nonneg _) hn)) _
  simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [WithLp.prod_norm_sq_eq_of_L2,datum]
  change ‖(WithLp.toLp 2 ![(A.setting.n z * A.setting.ρ z : ℝ),
    (A.setting.n z * sigma A.setting z : ℝ)] : ScalarPair)‖^2 + ‖(0 : Covector)‖^2 ≤ _
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  exact add_le_add ((congrArg (· ^ (2:ℕ)) (Complex.norm_real _)).trans_le (hs _))
    ((congrArg (· ^ (2:ℕ)) (Complex.norm_real _)).trans_le (hs _))

theorem datum_bulk :
    eLpNorm (datum A) 2 (slab s) ≤ ENNReal.ofReal (2*fluxCost K₀ * η) := by
  have hr : eLpNorm A.setting.ρ 2 (A.B.measure A.z) ≤ ENNReal.ofReal (K₀*η) :=
    le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) A.bounds.flux
  have hs : eLpNorm (sigma A.setting) 2 (A.B.measure A.z) ≤ ENNReal.ofReal (K₀*η) :=
    le_trans (le_trans le_add_self le_self_add) A.bounds.flux
  have hm := CutTrace.slab_measurable (A.assumptions.rho_continuous (CutTrace.rows A.setting))
  have hk := zero_lt_one.trans_le A.input.one
  have hη := A.positive
  have hc : 0 ≤ fluxCost K₀ := by unfold fluxCost; positivity
  refine le_trans (b := eLpNorm A.setting.ρ 2 (slab s) + eLpNorm (sigma A.setting) 2 (slab s)) ?_
    ((add_le_add (unweight A hr) (unweight A hs)).trans_eq (by
      rw [mul_assoc,two_mul,ENNReal.ofReal_add (by positivity) (by positivity)]))
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,add_sq]
  refine le_trans (b := eLpNorm A.setting.ρ 2 (slab s)^2 + eLpNorm (sigma A.setting) 2 (slab s)^2)
    ?_ (add_le_add le_self_add le_rfl)
  rw [RaySup.sq_norm,RaySup.sq_norm,RaySup.sq_norm,← lintegral_add_left' (hm.enorm.pow_const (2:ℕ))]
  exact lintegral_mono_ae ((RaySup.mem_strip s).mono fun _ hz => datum_sq A hz)

end Curvature.Optical.Bootstrap.GraphSource
