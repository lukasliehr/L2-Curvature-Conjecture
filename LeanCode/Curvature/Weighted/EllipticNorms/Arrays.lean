import Curvature.Weighted.MetricGradients
import Curvature.Elliptic.Conventions.Basic

/-!
# Ordered weak gradients and Hessians

Part 3, `st:weighted-elliptic-a:norms`, items 1 and 3. Use the
existing multi-index derivative representatives and identify the
full ordered strings with the Hilbert tuples of the elliptic
conventions.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Weighted

open Sobolev Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E} {G : X → Gradient 3 E} {H : X → Gradient 3 (Gradient 3 E)}

def hessian (Ω : Region) (f : X → E) (x : X) : Gradient 3 (Gradient 3 E) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => derivative Ω (unitIndex i + unitIndex j) f x

theorem hessian_sq (Ω : Region) (f : X → E) (x : X) :
    ‖hessian Ω f x‖ ^ 2 = ∑ i, ∑ j, ‖derivative Ω (unitIndex i + unitIndex j) f x‖ ^ 2 :=
  Elliptic.hessian_sq _

theorem hessian_eq_ordered (Ω : Region) (f : X → E) (x : X) :
    ‖hessian Ω f x‖ = ‖ordered Ω 2 f x‖ := by
  let e : (Fin 3 × StringIndex 1) ≃ StringIndex 2 := Fin.consEquiv (fun _ => Fin 3)
  let a : Fin 3 ≃ StringIndex 1 :=
    ⟨fun i _ => i,fun σ => σ 0,fun _ => rfl,fun σ => funext fun i =>
      congrArg σ (Subsingleton.elim _ _)⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hessian_sq,ordered_norm_sq,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp a]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = ‖derivative Ω (multiplicity (Fin.cons (α := fun _ => Fin 3) i (a j))) f x‖ ^ 2
  rw [multiplicity_cons,multiplicity_one]
  rfl

theorem LocalSobolev.weak_hessian (h : LocalSobolev Ω 2 f) :
    Elliptic.WeakHessian Ω f (hessian Ω f) := by
  apply (Elliptic.weak_hessian_iff (h.of_le (by decide : 1 ≤ 2)).weak_gradient).mpr
  intro i j
  have ht := h.first_partial j (α := unitIndex i) (by simp)
  rw [HasWeakPartial,coordinateDirections_unit] at ht
  exact ht

variable [CompleteSpace E]

theorem LocalSobolev.gradient_local (h : LocalSobolev Ω 1 f) :
    LocalL2 Ω (gradient Ω f) := by
  intro K hk hc
  exact memLp_piLp_iff.mpr fun i => h.partial_local (α := unitIndex i) (by simp) K hk hc

theorem LocalSobolev.hessian_local (h : LocalSobolev Ω 2 f) :
    LocalL2 Ω (hessian Ω f) := by
  intro K hk hc
  exact memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr fun j =>
    h.partial_local (α := unitIndex i + unitIndex j) (by simp) K hk hc

theorem LocalSobolev.weak_derivative_gradient (h : LocalSobolev Ω 2 f) :
    HasWeakGradient Ω (gradient Ω f) (hessian Ω f) := by
  have h₁ := h.of_le (by decide : 1 ≤ 2)
  exact (Elliptic.weak_hessian_eq h₁.weak_gradient h₁.gradient_local.locallyIntegrable
    h.hessian_local.locallyIntegrable).mp h.weak_hessian

theorem LocalSobolev.gradient_unique (h : LocalSobolev Ω 1 f) (hg : HasWeakGradient Ω f G) :
    gradient Ω f =ᵐ[vol Ω] G := by
  have he (i) := (h.first_weak i).unique (hg.2 i)
  filter_upwards [ae_all_iff.mpr he] with x hx using PiLp.ext (hx)

theorem LocalSobolev.hessian_unique (h : LocalSobolev Ω 2 f) (hh : Elliptic.WeakHessian Ω f H) :
    hessian Ω f =ᵐ[vol Ω] H := by
  have he (i j) := (h.weak_hessian i j).unique (hh i j)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx
  exact PiLp.ext fun i => PiLp.ext (hx i)

omit [CompleteSpace E] in
theorem local_of_gradient (hf : LocalL2 Ω f) (hg : LocalL2 Ω G) (hd : HasWeakGradient Ω f G) :
    LocalSobolev Ω 1 f := by
  refine ⟨hf,fun a => ?_⟩
  obtain ⟨a,ha⟩ := a
  change ∃ v, LocalL2 Ω v ∧ HasWeakPartial Ω a f v
  have hm := mem_indices.mp ha
  induction a using index_induction with
  | base =>
    exact ⟨_,hf,by rw [HasWeakPartial,coordinateDirections_zero]; exact HasWeakDeriv.refl hd.1⟩
  | step a i ih =>
    rw [degree_step] at hm
    have hz : a = 0 := degree_eq_zero.mp (by omega)
    rw [hz,zero_add]
    exact ⟨_,fun K hk hc => (hg K hk hc).eval_piLp i,
      by rw [HasWeakPartial,coordinateDirections_unit]; exact hd.2 i⟩

theorem local_of_hessian (hf : LocalL2 Ω f) (hg : LocalL2 Ω G) (hh : LocalL2 Ω H)
    (hd : HasWeakGradient Ω f G) (he : HasWeakGradient Ω G H) :
    LocalSobolev Ω 2 f := by
  have h₁ := local_of_gradient hg hh he
  refine ⟨hf,fun a => ?_⟩
  obtain ⟨a,ha⟩ := a
  change ∃ v, LocalL2 Ω v ∧ HasWeakPartial Ω a f v
  have hm := mem_indices.mp ha
  induction a using index_induction with
  | base =>
    exact ⟨_,hf,by rw [HasWeakPartial,coordinateDirections_zero]; exact HasWeakDeriv.refl hd.1⟩
  | step a i ih =>
    rw [degree_step] at hm
    have ha' : degree a ≤ 1 := by omega
    let π := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => E) i
    refine ⟨_,fun K hk hc => (h₁.partial_local ha' K hk hc).continuousLinearMap_comp π,?_⟩
    exact ((hd.2 i).append ((h₁.partial ha').postcomp π)).perm
      (List.perm_append_comm.trans (coordinateDirections_step a i).symm)

end Curvature.Weighted
