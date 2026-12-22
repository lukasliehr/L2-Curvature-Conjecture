import Curvature.Optical.Negative.Bianchi.Frame

/-!
# Curvature entries in the chosen screen frame

For `st:mainresultpres:retained-null:bianchi` use the signed
normalizations of both covectors. The area entries are constant on
the frame domain, so the dual equality can be differentiated there.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bianchi.Frame
open NormalFoliation
open Tensor (oneFormEquiv)
open Bel.Null (Index J axis)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {o : f.Oriented} {p q : I × M} (F : Frame f o p)

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem dual (hq : q ∈ F.W) (i j : Index) :
    a.smooth.four q (F.e i q) (F.e j q) (f.B q) (f.L q) =
      2 * J i j * f.sigmaField o q := by
  letI := tangent_finite A q
  obtain ⟨b,hb,ho,ht,hn,ha⟩ := F.adapted hq
  have H := (ScreenAlgebra.identities (f.weyl q) hb ho).dual i j
  rw [ScreenAlgebra.epsilon_eq hb ho, ha, ha, Bel.Null.sigma, Bel.Null.rho,
    Bel.Null.incoming, Bel.Null.outgoing, ht, hn, Negative.curvature_value] at H
  exact H

theorem cross (i j : Index) :
    a.smooth.four p (f.B p) (F.e i p) (F.e j p) (f.L p) =
      f.rho p * (if i = j then 1 else 0) - f.sigmaField o p * J i j := by
  letI := tangent_finite A p
  have H := f.incomingCurvature_oriented F.hp (o.fibre p) (F.basis F.mem i) (F.basis F.mem j)
  rw [f.incomingCurvature_apply, F.area, F.ortho F.mem i j, F.basis_val, F.basis_val] at H
  exact H

theorem beta (i : Index) :
    a.smooth.four p (F.e i p) (f.L p) (f.B p) (f.L p) = 2 * F.comp f.beta i := by
  have h := f.beta_apply (F.basis F.mem i)
  rw [F.basis_val] at h
  rw [comp,h]
  ring

theorem betaBar (hq : q ∈ F.W) (i : Index) :
    a.smooth.four q (F.e i q) (f.B q) (f.B q) (f.L q) =
      2 * oneFormEquiv _ (f.betaBar q) (F.e i q) := by
  have h := f.betaBar_apply (F.basis hq i)
  rw [F.basis_val] at h
  rw [h]
  ring

theorem spatial_slots (c i j : Index) :
    a.smooth.four p (F.e c p) (F.e i p) (F.e j p) (f.L p) =
      (if i = j then 1 else 0) * F.comp f.beta c - (if c = j then 1 else 0) * F.comp f.beta i ∧
    a.smooth.four p (F.e c p) (F.e i p) (f.B p) (F.e j p) =
      (if i = j then 1 else 0) * F.comp f.betaBar c -
      (if c = j then 1 else 0) * F.comp f.betaBar i := by
  letI := tangent_finite A p
  obtain ⟨b,hb,ho,ht,hn,ha⟩ := F.adapted F.mem
  have H := ScreenAlgebra.identities (f.weyl p) hb ho
  have hl : Bel.Null.outgoing b = f.L p := by rw [Bel.Null.outgoing,ht,hn]; rfl
  have hm : Bel.Null.incoming b = f.B p := by rw [Bel.Null.incoming,ht,hn]; rfl
  have h₁ (k) : Bel.Null.beta b (a.smooth.curvatureTensor p) k = F.comp f.beta k := by
    rw [Bel.Null.beta, hl, hm, ha, Negative.curvature_value, F.beta]
    ring
  have h₂ (k) : Bel.Null.betaBar b (a.smooth.curvatureTensor p) k = F.comp f.betaBar k := by
    rw [Bel.Null.betaBar, hm, hl, ha, Negative.curvature_value, F.betaBar F.mem, comp]
    ring
  have hu := H.beta c i j
  have hv := H.betaBar c i j
  simp only [h₁,h₂,hl,hm,ha,Negative.curvature_value,ScreenAlgebra.delta] at hu hv
  exact ⟨hu,hv⟩

theorem L_B_B_L (f : Negative a O) (p : I × M) :
    a.smooth.four p (f.L p) (f.B p) (f.B p) (f.L p) = -4 * f.rho p := by
  rw [a.smooth.four_swap_first, Negative.rho]
  ring

theorem B_L_B_L (f : Negative a O) (p : I × M) :
    a.smooth.four p (f.B p) (f.L p) (f.B p) (f.L p) = 4 * f.rho p := by
  rw [Negative.rho]
  ring

theorem L_e_B_L (i : Index) :
    a.smooth.four p (f.L p) (F.e i p) (f.B p) (f.L p) = -2 * F.comp f.beta i := by
  rw [a.smooth.four_swap_first,F.beta,neg_mul]

theorem B_e_B_L (i : Index) :
    a.smooth.four p (f.B p) (F.e i p) (f.B p) (f.L p) = -2 * F.comp f.betaBar i := by
  rw [a.smooth.four_swap_first,F.betaBar F.mem,neg_mul,comp]

theorem L_B_e_L (i : Index) :
    a.smooth.four p (f.L p) (f.B p) (F.e i p) (f.L p) = -2 * F.comp f.beta i := by
  rw [a.smooth.pair_symmetry,a.smooth.four_swap_last,F.beta,neg_mul]

theorem L_B_B_e (i : Index) :
    a.smooth.four p (f.L p) (f.B p) (f.B p) (F.e i p) = 2 * F.comp f.betaBar i := by
  rw [a.smooth.pair_symmetry,a.smooth.four_swap_first,a.smooth.four_swap_last,
    neg_neg,F.betaBar F.mem,comp]

end Curvature.Optical.Bianchi.Frame
