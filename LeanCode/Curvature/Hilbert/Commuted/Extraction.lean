import Curvature.Hilbert.Commuted.Parallel
import Curvature.Hilbert.RoughEnergy.Basic

/-!
# Extracting the two commutators of a differentiated trace

Step 1 of `st:hilbert-b:commuted`. Inserting the intermediate
slot order `i k j` separates the derivative of the commutator on
the original tensor from a commutator acting also on its first
derivative slot. The metric trace is parallel in both terms.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)
open DivCurl (Frame frame_nonempty)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {s : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

attribute [local instance] tangent
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def swapHead (s : ℕ) : Fin (s+2) ≃ Fin (s+2) :=
  Equiv.swap 0 (0 : Fin (s+1)).succ

def swapNext (s : ℕ) : Fin (s+3) ≃ Fin (s+3) :=
  Equiv.swap (0 : Fin (s+2)).succ (0 : Fin (s+1)).succ.succ

theorem swapHead_apply (i j : Spatial) (J : Fin s → Spatial) :
    Fin.cons i (Fin.cons j J) ∘ swapHead s = Fin.cons j (Fin.cons i J) := by
  funext a
  rw [Function.comp_apply,swapHead]
  cases a using Fin.cases with
  | zero => rw [Equiv.swap_apply_left]; rfl
  | succ a =>
    cases a using Fin.cases with
    | zero => rw [Equiv.swap_apply_right]; rfl
    | succ a =>
      rw [Equiv.swap_apply_of_ne_of_ne (by simp)
        (fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h))]
      rfl

theorem swapNext_apply (i j k : Spatial) (J : Fin s → Spatial) :
    Fin.cons i (Fin.cons j (Fin.cons k J)) ∘ swapNext s =
      Fin.cons i (Fin.cons k (Fin.cons j J)) := by
  funext a
  rw [Function.comp_apply,swapNext]
  cases a using Fin.cases with
  | zero => rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]; rfl
  | succ a =>
    cases a using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ a =>
      cases a using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ a =>
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => Fin.succ_ne_zero a.succ (Fin.succ_injective _ h))
          (fun h => Fin.succ_ne_zero a (Fin.succ_injective _ (Fin.succ_injective _ h)))]
        rfl

def K (T : Field X M 0 s) : Field X M 0 (s+2) :=
  D (D T) - reindex (swapHead s) (D (D T))

theorem K_components (T : Field X M 0 s) (e : Frame hg p) (i j : Spatial) (J : Fin s → Spatial) :
    components e.val 0 _ (K hg T p) (Fin.elim0,Fin.cons i (Fin.cons j J)) =
      components e.val 0 _ (D (D T) p) (Fin.elim0,Fin.cons i (Fin.cons j J)) -
      components e.val 0 _ (D (D T) p) (Fin.elim0,Fin.cons j (Fin.cons i J)) := by
  rw [K,Pi.sub_apply,map_sub,Pi.sub_apply,reindex,permute_components,Equiv.symm_symm,swapHead_apply]

omit [IsManifold I ∞ M] in
private theorem sub_regular {F G : Field X M 0 s}
    (hF : Rg F univ) (hG : Rg G univ) : Rg (F-G) univ := by
  intro χ hχ i j
  exact ((hF χ hχ i j).sub (hG χ hχ i j)).congr (by intro x _; simp [inChart])

private theorem cov_sub {F G : Field X M 0 s} (hF : Rg F univ) (hG : Rg G univ)
    (V : TangentField X M) (p : M) :
    covAlong b hg.toSmoothMetric V (F-G) p =
      covAlong b hg.toSmoothMetric V F p - covAlong b hg.toSmoothMetric V G p := by
  apply eq_sub_of_add_eq
  rw [← covAlong_add hg.toSmoothMetric V isOpen_univ (mem_univ p) (sub_regular hF hG) hG,
    sub_add_cancel]

private theorem dk {T : Field X M 0 s} (hT : Rg T univ) (e : Frame hg p)
    (i j k : Spatial) (J : Fin s → Spatial) :
    components e.val 0 _ (D (K hg T) p) (Fin.elim0,Fin.cons i (Fin.cons j (Fin.cons k J))) =
      components e.val 0 _ (D (D (D T)) p) (Fin.elim0,Fin.cons i (Fin.cons j (Fin.cons k J))) -
      components e.val 0 _ (D (D (D T)) p) (Fin.elim0,Fin.cons i (Fin.cons k (Fin.cons j J))) := by
  have hh := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
    (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hT)
  let V : TangentField X M := fun _ => e.val i
  have he := cov_sub hg hh (reindex_regular (swapHead s) hh) V p
  rw [cov_reindex hg _ hh V p] at he
  rw [← insert_basis,covariantDerivative_insert]
  change components _ _ _ (covAlong b hg.toSmoothMetric V (K hg T) p) _ = _
  rw [K,he,map_sub,Pi.sub_apply,permute_components,Equiv.symm_symm,swapHead_apply]
  simp only [covAlong,V,← covariantDerivative_insert,insert_basis]

private theorem traced (e : Frame hg p) (F : Tensor (TangentSpace I p) 0 (s+2))
    (J : Fin s → Spatial) :
    components e.val 0 s (tracePair (hg.flat p) F) (Fin.elim0,J) =
      ∑ i, components e.val 0 _ F (Fin.elim0,Fin.cons i (Fin.cons i J)) := by
  have he : Matrix.of (fun i j => hg.flat p (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    exact e.property i j
  rw [tracePair_components _ e.val (hg.symm p),he,inv_one]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem drough {T : Field X M 0 s} (hT : Rg T univ) (e : Frame hg p)
    (k : Spatial) (J : Fin s → Spatial) :
    components e.val 0 _ (D (rough hg T) p) (Fin.elim0,Fin.cons k J) =
      ∑ i, components e.val 0 _ (D (D (D T)) p) (Fin.elim0,Fin.cons k (Fin.cons i (Fin.cons i J))) := by
  have hh := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
    (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hT)
  let V : TangentField X M := fun _ => e.val k
  rw [← insert_basis,covariantDerivative_insert]
  change components _ _ _ (covAlong b hg.toSmoothMetric V (trace hg (D (D T))) p) _ = _
  rw [cov_trace hg hh V p,traced hg e]
  simp only [covAlong,V,← covariantDerivative_insert,insert_basis]

theorem step {T : Field X M 0 s} (hT : Rg T univ) :
    rough hg (D T) - D (rough hg T) =
      trace hg (D (K hg T)) + trace hg (reindex (swapNext s) (K hg (D T))) := by
  funext p
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  apply (components e.val _ _).injective
  funext ⟨i,J⟩
  obtain ⟨⟨k,J⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (s+1) => Spatial)).surjective J
  have hc : (Fin.consEquiv (fun _ : Fin (s+1) => Spatial)) (k,J) = Fin.cons k J := rfl
  rw [Subsingleton.elim i Fin.elim0,Pi.sub_apply,Pi.add_apply,map_sub,map_add,Pi.sub_apply,
    Pi.add_apply,hc,rough_components hg e,drough hg hT e,trace,trace,
    traced hg e,traced hg e,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dk hg hT e,reindex,permute_components,Equiv.symm_symm,swapNext_apply,K_components hg (D T) e]
  ring

end Curvature.Hilbert.Commuted
