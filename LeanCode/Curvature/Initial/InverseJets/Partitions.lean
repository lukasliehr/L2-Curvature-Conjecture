import Curvature.Initial.InverseJets.Arguments

/-!
# The one-block equation and the proper partitions

In `st:fd057-1:inverse-jets`, charge each block separately.
The ordered partition enumerates each input position exactly once,
so the parameter count in every multilinear evaluation is at most
the count in the original word, even if directions repeat.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.InverseJets
open Parabolic.Graph (Plane Ambient)
open Calculus (properPartitions chainTerm chainTerm_apply partSize_lt chain_split)

variable {n : ℕ} {x : Source} {G : Source → Ambient} {R : Source → ℝ} {r : Target → ℝ}
    {M L C : ℝ} {w : Fin n → Letter}

def timeSlope (r : Target → ℝ) (p : Target) := fderiv ℝ r p (0,1,0)

theorem timeSlope_apply (r : Target → ℝ) (p : Target) (a : ℝ) :
    fderiv ℝ r p (time a) = timeSlope r p * a := by
  have he : time a = a • time 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem principal (hn : 0 < n) (hG : ContDiffAt ℝ n G x)
    (hR : ContDiffAt ℝ n R x) (hr : ContDiffAt ℝ n r (arguments G R x))
    (he : R =ᶠ[𝓝 x] fun y => -r (arguments G R y)) (w : Fin n → Letter) :
    (1 + timeSlope r (arguments G R x)) * jet R x w =
      -(fderiv ℝ r (arguments G R x) (jet (base G) x w) +
        ∑ π ∈ properPartitions n, chainTerm r (arguments G R) x π (direction ∘ w)) := by
  have ha := arguments_smooth hG hR
  have hz : R + r ∘ arguments G R =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [he] with y hy
    rw [Pi.add_apply,Function.comp_apply,hy,neg_add_cancel]
  have hc := (hz.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
  rw [iteratedFDeriv_add_apply hR (hr.comp x ha),chain_split hn hr ha,
    iteratedFDeriv_const_of_ne hn.ne',Pi.zero_apply] at hc
  have hh : jet R x w + (fderiv ℝ r (arguments G R x) (jet (arguments G R) x w) +
      (∑ π ∈ properPartitions n, chainTerm r (arguments G R) x π) (direction ∘ w)) = 0 :=
    DFunLike.congr_fun hc (direction ∘ w)
  rw [_root_.sum_apply,jet_arguments hG hR,map_add,timeSlope_apply] at hh
  linear_combination hh

theorem weight_parts (w : Fin n → Letter) (π : OrderedFinpartition n) :
    (∑ i, weight (w ∘ π.emb i)) = weight w :=
  π.sum_sigma_eq_sum (fun j => param (w j))

theorem weight_block (w : Fin n → Letter) (π : OrderedFinpartition n) (i : Fin π.length) :
    weight (w ∘ π.emb i) ≤ weight w := by
  rw [← weight_parts w π]
  exact Finset.single_le_sum (f := fun i => weight (w ∘ π.emb i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem proper_charge (hG : ContDiffAt ℝ n G x) (hR : ContDiffAt ℝ n R x)
    (hw : weight w ≤ 2) (π : OrderedFinpartition n) :
    (∑ i, charged (jet (arguments G R) x (w ∘ π.emb i))) ≤ 2 := by
  refine le_trans ?_ ((weight_parts w π).trans_le hw)
  exact Finset.sum_le_sum fun i _ => arguments_charge (π.partSize_pos i)
    (hG.of_le (by exact_mod_cast π.partSize_le i))
    (hR.of_le (by exact_mod_cast π.partSize_le i)) _

theorem one_block_bound {p : Target} (hr : Restricted (iteratedFDeriv ℝ 1 r p) M)
    (hM : 0 ≤ M) (hL : 0 ≤ L) {v : Target} (hv : ‖v‖ ≤ L) :
    |fderiv ℝ r p v| ≤ cost 1 L * M := by
  have hw : (∑ _ : Fin 1, charged v) ≤ 2 := by
    rw [Fin.sum_univ_one,charged]
    split <;> decide
  have hh := hr.bound hM hL (fun _ => v) (fun _ => hv) hw
  rw [iteratedFDeriv_one_apply] at hh
  exact hh

theorem proper_bound (hG : ContDiffAt ℝ n G x) (hR : ContDiffAt ℝ n R x)
    (hw : weight w ≤ 2) (π : OrderedFinpartition n) (hp : π ∈ properPartitions n)
    (hr : Restricted (iteratedFDeriv ℝ π.length r (arguments G R x)) M)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hb : ∀ i, ‖jet G x (w ∘ π.emb i)‖ ≤ L)
    (ih : ∀ m < n, ∀ v : Fin m → Letter, weight v ≤ 2 → |jet R x v| ≤ C) :
    |chainTerm r (arguments G R) x π (direction ∘ w)| ≤ cost π.length (argumentCost L C) * M := by
  rw [chainTerm_apply]
  refine hr.bound hM (by unfold argumentCost baseCost; positivity)
    (fun i => jet (arguments G R) x (w ∘ π.emb i)) ?_ (proper_charge hG hR hw π)
  intro i
  exact arguments_bound (π.partSize_pos i) (hG.of_le (by exact_mod_cast π.partSize_le i))
    (hR.of_le (by exact_mod_cast π.partSize_le i)) (hb i)
    (ih _ (partSize_lt hp i) _ ((weight_block w π i).trans hw))

end Curvature.Initial.InverseJets
