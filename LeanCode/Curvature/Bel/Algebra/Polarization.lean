import Curvature.Bel.Maxwell
import Curvature.Bel.Background

/-!
# Polarization on the timelike cone

For Theorem 19.12 (`sc:bel:algebra`), continue a quadratic identity
from unit timelike vectors to every vector. Only the scalar parameter
of a line needs a topology.
-/

open Filter Module Set
open scoped Topology
noncomputable section

namespace Curvature.Bel

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem unit_polarization (L B : LinearMap.BilinForm ℝ V)
    {T : V} (ht : L T T = -1) (h : ∀ X, L X X = -1 → B X X = 0)
    (X Y : V) : B X Y + B Y X = 0 := by
  have timelike (Z : V) (hz : L Z Z < 0) : B Z Z = 0 := by
    let r := Real.sqrt (-L Z Z)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hz)).ne'
    have h₂ : r^2 = -L Z Z := Real.sq_sqrt (neg_nonneg.mpr hz.le)
    have hu : L (r⁻¹ • Z) (r⁻¹ • Z) = -1 := by
      rw [map_smul L,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
        inv_pow,h₂,inv_neg,neg_mul,inv_mul_cancel₀ hz.ne]
    have hb := h _ hu
    rw [map_smul B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at hb
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (inv_ne_zero hr))).resolve_left
      (inv_ne_zero hr)
  have line (A : LinearMap.BilinForm ℝ V) (Z : V) (t : ℝ) :
      A (T + t • Z) (T + t • Z) = A T T + t * A T Z + t * A Z T + t^2 * A Z Z := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have diag (Z : V) : B Z Z = 0 := by
    have hc : Continuous (fun t : ℝ => L (T + t • Z) (T + t • Z)) := by
      simp only [line]
      fun_prop
    have h₀ : ∀ᶠ t : ℝ in 𝓝 0, L (T + t • Z) (T + t • Z) < 0 :=
      hc.continuousAt.eventually (gt_mem_nhds (by simpa using ht.trans_lt neg_one_lt_zero))
    have h₁ : ∀ᶠ t : ℝ in 𝓝 0, L (T + (-t) • Z) (T + (-t) • Z) < 0 :=
      (continuous_neg.tendsto' 0 0 (neg_zero : -(0:ℝ) = 0)).eventually h₀
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,htp,hplus,hminus⟩ := (hpos.and
      ((h₀.and h₁).filter_mono nhdsWithin_le_nhds)).exists
    have hp := timelike _ hplus
    have hm := timelike _ hminus
    rw [line,h _ ht] at hp hm
    have hz : t^2 * B Z Z = 0 := by linarith only [hp,hm]
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (ne_of_gt htp))
  have hs := diag (X + Y)
  simp only [map_add,LinearMap.add_apply,diag,zero_add,add_zero] at hs
  exact (add_comm _ _).trans hs

variable [FiniteDimensional ℝ V]

/-- Fix the last two slots and view the first two as a bilinear form. -/
def firstPair (F : Tensor V 0 4) (x y : V) : LinearMap.BilinForm ℝ V := by
  let A := Tensor.covariantEquiv V 4 F
  have hu (z t : V) : A ![z,t,x,y] = A (Function.update ![0,t,x,y] (0 : Slot) z) :=
    congrArg A (by funext i; fin_cases i <;> rfl)
  have hv (z t : V) : A ![z,t,x,y] = A (Function.update ![z,0,x,y] (1 : Slot) t) :=
    congrArg A (by funext i; fin_cases i <;> rfl)
  refine LinearMap.mk₂ ℝ (fun z t => A ![z,t,x,y]) ?_ ?_ ?_ ?_
  · intro z w t; rw [hu,hu z,hu w,MultilinearMap.map_update_add]
  · intro a z t; rw [hu,hu z,MultilinearMap.map_update_smul]
  · intro z t w; rw [hv,hv z t,hv z w,MultilinearMap.map_update_add]
  · intro a z t; rw [hv,hv z t,MultilinearMap.map_update_smul]

theorem firstPair_apply (F : Tensor V 0 4) (x y z t : V) :
    firstPair F x y z t = value F z t x y := rfl

/-- Equality on a frame in the two free slots suffices. -/
theorem lastPair_zero (b : Basis Slot ℝ V) (F : Tensor V 0 4) (T : V)
    (h : ∀ i j, value F T T (b i) (b j) = 0) (X Y : V) : value F T T X Y = 0 := by
  let A := ((Tensor.covariantEquiv V 4 F).curryLeft T).curryLeft T
  have ha (v : Fin 2 → V) : A v = value F T T (v 0) (v 1) := by
    unfold A
    rw [MultilinearMap.curryLeft_apply,MultilinearMap.curryLeft_apply,value]
    exact congrArg (Tensor.covariantEquiv V 4 F) (by funext i; fin_cases i <;> rfl)
  have hz : A = 0 := by
    refine WeylArray.basis_multilinear_ext b fun v => ?_
    exact (ha _).trans (h _ _)
  exact (ha ![X,Y]).symm.trans (by rw [hz]; rfl)

end Curvature.Bel
