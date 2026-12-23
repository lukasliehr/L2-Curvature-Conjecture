import Curvature.Optical.InitialCap.Expansion.Components
import Curvature.Optical.InitialCap.Expansion.Cutoff

/-!
# Norms of the traced fields

For Lemma `st:fd096-3:expansion`. Every tensor whose components have order one half satisfies all
norm bounds on the sections. This covers the eight fields of the list, the normal derivatives of
the lapse and of the trace, the scalars `H` and `H-bν` and the covariant angular derivative of the
null second form.
-/

open Filter MeasureTheory Metric Set Matrix Module
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Parabolic.Graph (Field Ambient Plane)
open Sharp (X Cutoff)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Bootstrap

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- All norms of a tensor of order one half on a section: the interpolation norms of orders one
half and one eighth, the area norms of exponents two and four and the heat sum. -/
structure TensorBound {q : ℕ} {K : ℝ} (P : Comparable K) (p : Profiles) (G : Bootstrap.Field q)
    (B : ℝ) : Prop where
  half : Planar.fractional (Root.leaf P) (1/2) G ≤ ENNReal.ofReal B
  eighth : Planar.fractional (Root.leaf P) (1/8) G ≤ ENNReal.ofReal B
  two : areaNorm P 2 G ≤ ENNReal.ofReal B
  four : areaNorm P 4 G ≤ ENNReal.ofReal B
  heat : heatBlocks p (Root.leaf P) G ≤ ENNReal.ofReal B

theorem TensorBound.mono {q : ℕ} {K : ℝ} {P : Comparable K} {p : Profiles} {G : Bootstrap.Field q}
    {B B' : ℝ} (h : TensorBound P p G B) (hB : B ≤ B') : TensorBound P p G B' :=
  have hh := ENNReal.ofReal_le_ofReal hB
  ⟨h.half.trans hh,h.eighth.trans hh,h.two.trans hh,h.four.trans hh,h.heat.trans hh⟩

namespace Family
variable {ι : Type*} {F : Family ι} {q : ℕ} {G : ∀ _ : ι, Bootstrap.Field q}

theorem HalfTensor.bounds (h : F.HalfTensor G) (C : Cutoff) (p : Profiles) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, TensorBound (F.P i) p (G i) (A * F.η i) := by
  obtain ⟨A₁,h₁,k₁⟩ := h.fractional C p (s := 1/2) (by norm_num) le_rfl
  obtain ⟨A₂,h₂,k₂⟩ := h.fractional C p (s := 1/8) (by norm_num) (by norm_num)
  obtain ⟨A₃,h₃,k₃⟩ := h.area
  obtain ⟨A₄,h₄,k₄⟩ := h.heat C p
  have hm {a : ℝ} (ha : a ≤ A₁+A₂+A₃+A₄) (i : ι) :
      ENNReal.ofReal (a * F.η i) ≤ ENNReal.ofReal ((A₁+A₂+A₃+A₄) * F.η i) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (F.nonneg i))
  exact ⟨A₁+A₂+A₃+A₄,by positivity,fun i => ⟨(k₁ i).trans (hm (by linarith) i),
    (k₂ i).trans (hm (by linarith) i),(k₃ i).1.trans (hm (by linarith) i),
    (k₃ i).2.trans (hm (by linarith) i),(k₄ i).trans (hm (by linarith) i)⟩⟩

variable (F)

theorem tensor_chi : F.HalfTensor fun i => (F.S i).bilinear ((F.C i).chi (F.w i)) :=
  F.tensor_bilinear F.half_chi

theorem tensor_kP : F.HalfTensor fun i => (F.S i).bilinear ((F.C i).kP (F.w i)) :=
  F.tensor_bilinear F.half_kP

theorem tensor_kappa : F.HalfTensor fun i => (F.S i).covector ((F.C i).kappa (F.w i)) :=
  F.tensor_covector F.half_kappa

theorem tensor_zeta : F.HalfTensor fun i => (F.S i).covector ((F.C i).zeta (F.w i)) :=
  F.tensor_covector F.half_zeta

theorem tensor_dlogb : F.HalfTensor fun i => (F.S i).covector ((F.C i).dlogb (F.w i)) :=
  F.tensor_covector F.half_dlogb

theorem tensor_kappaBar : F.HalfTensor fun i => (F.S i).covector ((F.C i).kappaBar (F.w i)) :=
  F.tensor_covector F.half_kappaBar

theorem tensor_d : F.HalfTensor fun i => (F.S i).scalar ((F.C i).d (F.w i)) :=
  F.tensor_scalar F.half_d

theorem tensor_nu : F.HalfTensor fun i => (F.S i).scalar ((F.C i).nu (F.w i)) :=
  F.tensor_scalar F.half_nu

theorem tensor_cChi : F.HalfTensor fun i => (F.S i).bilinear fun x =>
    (F.C i).cChi (F.w i) x (F.e i) := F.tensor_bilinear F.half_cChi

section Normal
variable {F} (A : F.Normal)
include A

theorem half_H : Half F.η (fun i y => (F.C i).H (F.w i) (F.Y i y)) :=
  (((F.half_d.mul' F.tame_b.coef).neg).sub ((F.half_Nb A).add (F.half_Nb A))).congr
    fun i y => by
      simp only [Slice.H]
      ring

theorem half_Hnu : Half F.η (fun i y => (F.C i).H (F.w i) (F.Y i y) -
    (F.C i).b (F.w i) (F.Y i y) * (F.C i).nu (F.w i) (F.Y i y)) :=
  ((half_H A).sub (F.half_nu.mul' F.tame_b.coef)).congr fun i y => by ring

theorem tensor_Nb : F.HalfTensor fun i => (F.S i).scalar fun x =>
    (F.C i).normal (F.w i) x ((F.C i).b (F.w i)) := F.tensor_scalar (F.half_Nb A)

theorem tensor_Ntau : F.HalfTensor fun i => (F.S i).scalar fun x =>
    (F.C i).normal (F.w i) x ((F.C i).tau (F.w i)) := F.tensor_scalar (F.half_Ntau A)

theorem tensor_dPtau : F.HalfTensor fun i => (F.S i).covector fun x =>
    (F.C i).dP (F.w i) x ((F.C i).tau (F.w i)) := F.tensor_covector (F.half_dPtau A)

theorem tensor_H : F.HalfTensor fun i => (F.S i).scalar ((F.C i).H (F.w i)) :=
  F.tensor_scalar (half_H A)

theorem tensor_Hnu : F.HalfTensor fun i => (F.S i).scalar fun x => (F.C i).H (F.w i) x -
    (F.C i).b (F.w i) x * (F.C i).nu (F.w i) x := F.tensor_scalar (half_Hnu A)

end Normal
end Family
end Curvature.Optical.InitialCap
