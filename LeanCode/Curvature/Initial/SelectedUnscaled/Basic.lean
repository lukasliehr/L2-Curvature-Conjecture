import Curvature.Initial.EnergyMap

/-!
# Prefactor-one Cauchy map

Theorem 68.8, step 4. The Fourier normalization is removed
after applying the two signed rows. The inverse uses the same
two rows and the reciprocal normalization.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.SelectedUnscaled
open FIO.Spectral (Energy)
open Parabolic.Graph (Field)
open Inversion (Data Seed)
open CauchyRows (Rows scale first)
open EnergyMap (J₁ synthesis synthesis₂ E₂)
open EnergyComparison (E Eg Dg)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000


def cF : ℝ := (2*π:ℝ)^(3/2:ℝ)

theorem cF_pos : 0 < cF := by unfold cF; positivity

theorem cF_ne : (cF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cF_pos.ne'

theorem cF_norm : ‖(cF:ℂ)‖ = cF := by rw [Complex.norm_real,Real.norm_of_nonneg cF_pos.le]

def scaled {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) : X ≃L[ℂ] Y where
  toFun x := (cF:ℂ) • e x
  invFun y := (cF:ℂ)⁻¹ • e.symm y
  left_inv x := by dsimp only; rw [map_smul,e.symm_apply_apply,inv_smul_smul₀ cF_ne]
  right_inv y := by dsimp only; rw [map_smul,e.apply_symm_apply,smul_inv_smul₀ cF_ne]
  map_add' x y := by rw [map_add,smul_add]
  map_smul' c x := by rw [map_smul,RingHom.id_apply,smul_comm]
  continuous_toFun := continuous_const.smul e.continuous
  continuous_invFun := continuous_const.smul e.symm.continuous

variable {g gbar : Field} {u : Seed} {R₀ : ℝ} {D : Data g gbar u R₀}
    (r : Rows D 4)

def Q (h : FIO.H) : Energy := (cF:ℂ) • J₁.symm (r.A h)

def inverse (z : Energy) : FIO.H := (cF:ℂ)⁻¹ • r.A.symm (J₁ z)

def equiv : FIO.H ≃L[ℂ] Energy := scaled (r.A.trans J₁.symm)

theorem equiv_apply (h : FIO.H) : equiv r h = Q r h := rfl
theorem equiv_symm (z : Energy) : (equiv r).symm z = inverse r z := rfl

theorem J₁_Q (h : FIO.H) : J₁ (Q r h) = (cF:ℂ) • r.A h := by
  rw [Q,map_smul,J₁.apply_symm_apply]

theorem inverse_Q (h : FIO.H) : inverse r (Q r h) = h :=
  (equiv r).symm_apply_apply h

theorem Q_inverse (z : Energy) : Q r (inverse r z) = z :=
  (equiv r).apply_symm_apply z

theorem normalized (h : FIO.H) :
    Q r h = (cF:ℂ) • synthesis r (scale.symm h) := by
  rw [EnergyMap.forward,scale.apply_symm_apply]
  rfl

theorem scaled_input (h : FIO.H) :
    Q r h = synthesis r (scale.symm ((cF:ℂ) • h)) := by
  rw [normalized,map_smul,map_smul]

end Curvature.Initial.SelectedUnscaled
