import Curvature.Optical.NormalRays.Coefficient

/-!
# First and second spatial variations of the symbol coefficient

For `st:fd031-1:quadratic-symbol` differentiate on fixed-time
slices. This works unchanged at either endpoint and keeps the
matrix multiplication order in the inverse derivative.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Space)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

section Lines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Set ℝ} {f : Event → V} (hf : Slab.Smooth I f) {t : ℝ} (ht : t ∈ I)
    (x u v : Space)

include hf ht

theorem along :
    HasDerivAt (fun r : ℝ => f (t,x + r • u)) (spatialDeriv f (t,x) u) 0 :=
  ((hf.spatial ht).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt u

theorem along_first :
    HasDerivAt (fun r : ℝ => spatialDeriv f (t,x + r • u) v)
      (spatialDeriv (spatialDeriv f) (t,x) u v) 0 := by
  have hd : HasDerivAt (fun r : ℝ => spatialDeriv f (t,x + r • u))
      (spatialDeriv (spatialDeriv f) (t,x) u) 0 :=
    (((hf.spatial ht).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x).hasFDerivAt.hasLineDerivAt u
  simpa only [map_zero,add_zero] using hd.clm_apply (hasDerivAt_const (0:ℝ) v)

end Lines

variable {B : NormalBounds} (D : NormalData B) {t : ℝ} (ht : t ∈ Icc 0 B.L) (x u v : Space)

local notation "d" => spatialDeriv
local notation "z" => (t,x)

def lapseSq (a : Event) := D.n a ^ 2

theorem smooth_lapseSq : Slab.Smooth (Icc 0 B.L) D.lapseSq := by
  intro y hy
  obtain ⟨U,f,ho,hm,hf,he⟩ := D.smooth_n y hy
  exact ⟨U,fun a => f a ^ 2,ho,hm,hf.pow 2,he.fun_comp (· ^ (2:ℕ))⟩

include ht

theorem G_first :
    d D.G z v = -D.G z * d D.g z v * D.G z := by
  obtain ⟨hi,he⟩ := Einstein.matrix_inverse_differential (D.g_pos ht x).det_pos.ne'
  exact (DFunLike.congr_fun (fderiv_comp x (hi.differentiableAt (by simp))
    ((D.smooth_g.spatial ht).differentiable (by simp) x)) v).trans (he _)

theorem G_second :
    d (d D.G) z u v =
      (-d D.G z u * d D.g z v + -D.G z * d (d D.g) z u v) * D.G z +
        -D.G z * d D.g z v * d D.G z u := by
  have hG := along D.smooth_G ht x u
  have hh := (hG.neg.mul (along_first D.smooth_g ht x u v)).mul hG
  have h := along_first D.smooth_G ht x u v
  simp only [Pi.mul_apply,Pi.neg_apply,zero_smul,add_zero] at hh
  exact (h.congr_of_eventuallyEq (.of_forall fun _ => (D.G_first ht _ v).symm)).unique hh

theorem lapseSq_first : d D.lapseSq z v = 2 * D.n z * d D.n z v := by
  have hn := along D.smooth_n ht x v
  have h := along D.smooth_lapseSq ht x v
  have hh := hn.mul hn
  simp only [lapseSq,sq] at h
  refine (h.unique hh).trans ?_
  simp only [zero_smul,add_zero]
  ring

theorem lapseSq_second :
    d (d D.lapseSq) z u v = 2 * (d D.n z u * d D.n z v + D.n z * d (d D.n) z u v) := by
  have hn := along D.smooth_n ht x u
  have hh := ((hn.const_mul 2).mul (along_first D.smooth_n ht x u v))
  have h := along_first D.smooth_lapseSq ht x u v
  simp only [zero_smul,add_zero] at hh
  have he : (fun r : ℝ => 2 * D.n (t,x + r • u) * d D.n (t,x + r • u) v) =ᶠ[𝓝 0]
      (fun r : ℝ => d D.lapseSq (t,x + r • u) v) :=
    .of_forall fun _ => (D.lapseSq_first ht _ v).symm
  exact ((h.congr_of_eventuallyEq he).unique hh).trans (by ring)

theorem Q_first : d D.Q z v = D.lapseSq z • d D.G z v + d D.lapseSq z v • D.G z := by
  have hh := (along D.smooth_lapseSq ht x v).smul (along D.smooth_G ht x v)
  simp only [zero_smul,add_zero] at hh
  exact (along D.smooth_Q ht x v).unique hh

theorem Q_second :
    d (d D.Q) z u v =
      (D.lapseSq z • d (d D.G) z u v + d D.lapseSq z u • d D.G z v) +
      (d D.lapseSq z v • d D.G z u + d (d D.lapseSq) z u v • D.G z) := by
  have h₁ := (along D.smooth_lapseSq ht x u).smul (along_first D.smooth_G ht x u v)
  have h₂ := (along_first D.smooth_lapseSq ht x u v).smul (along D.smooth_G ht x u)
  have hh := h₁.add h₂
  have h := along_first D.smooth_Q ht x u v
  simp only [zero_smul,add_zero] at hh
  exact (h.congr_of_eventuallyEq (.of_forall fun _ => (D.Q_first ht _ v).symm)).unique hh

end Curvature.Optical.NormalData
