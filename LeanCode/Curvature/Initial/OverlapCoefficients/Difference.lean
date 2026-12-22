import Curvature.Graph.JetBound.Flow
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Weighted differences under smooth substitution

A single factor in the chain rule always carries the small weight.
In the differentiated difference this factor is either the difference
of the outer differentials or the difference of the inner jets.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Curvature.Graph (JetBound)

variable {ι : Type*} {E U V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {x : ι → E} {w : ι → ℝ} {u v : ι → E → U}
    {O K : Set U} {f : U → V}

private theorem zero_difference (ho : IsOpen O) (hk : IsCompact K) (hko : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (h : ∀ i, u i (x i) ∈ K) (h' : ∀ i, v i (x i) ∈ K)
    (hu : JetBound n x (fun _ => 1) u) (hv : JetBound n x (fun _ => 1) v)
    (hd : JetBound n x w (fun i z => u i z - v i z)) :
    JetBound 0 x w (fun i z => f (u i z) - f (v i z)) := by
  have hl : LocallyLipschitzOn K f := by
    intro z hz
    obtain ⟨C,V,hV,hC⟩ :=
      ((hf.contDiffAt (ho.mem_nhds (hko hz))).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C,V,mem_nhdsWithin_of_mem_nhds hV,hC⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  obtain ⟨B,hB,hb⟩ := hd.estimate 0 (Nat.zero_le _)
  refine JetBound.of_zero (fun i =>
    ((hf.contDiffAt (ho.mem_nhds (hko (h i)))).comp _ (hu.smooth i)).sub
      ((hf.contDiffAt (ho.mem_nhds (hko (h' i)))).comp _ (hv.smooth i))) hd.nonneg
      (C := (L : ℝ) * B) (by positivity) ?_
  intro i
  have he := hb i
  rw [norm_iteratedFDeriv_zero] at he
  rw [mul_assoc]
  exact (hL.norm_sub_le (h i) (h' i)).trans (mul_le_mul_of_nonneg_left he L.coe_nonneg)

theorem difference (ho : IsOpen O) (hk : IsCompact K) (hko : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (h : ∀ i, u i (x i) ∈ K) (h' : ∀ i, v i (x i) ∈ K)
    (hu : JetBound n x (fun _ => 1) u) (hv : JetBound n x (fun _ => 1) v)
    (hd : JetBound n x w (fun i z => u i z - v i z)) :
    JetBound n x w (fun i z => f (u i z) - f (v i z)) := by
  induction n generalizing V with
  | zero => exact zero_difference ho hk hko hf h h' hu hv hd
  | succ n ih =>
    refine (zero_difference ho hk hko hf h h' hu hv hd).succ ?_
    have hf' := hf.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
    have h₁ := ih hf' (hu.lower (Nat.le_succ n)) (hv.lower (Nat.le_succ n))
      (hd.lower (Nat.le_succ n))
    have h₂ := (JetBound.compact _ ho hk hko hf' h' n).comp (hv.lower (Nat.le_succ n))
    let L := ContinuousLinearMap.compL ℝ E U V
    apply ((JetBound.fixed L h₁ hu.derivative).add ((h₂.post L).act hd.derivative)).congr
    intro i
    filter_upwards [((hu.smooth i).of_le (JetBound.finite 1)).eventually (by simp),
      ((hv.smooth i).of_le (JetBound.finite 1)).eventually (by simp),
      (hu.smooth i).continuousAt.eventually (ho.eventually_mem (hko (h i))),
      (hv.smooth i).continuousAt.eventually (ho.eventually_mem (hko (h' i)))] with z hz ht hz' ht'
    have hdu := hz.differentiableAt (by simp)
    have hdv := ht.differentiableAt (by simp)
    have hfu := (hf.contDiffAt (ho.mem_nhds hz')).differentiableAt (by simp)
    have hfv := (hf.contDiffAt (ho.mem_nhds ht')).differentiableAt (by simp)
    change _ = fderiv ℝ (fun y => (f ∘ u i) y - (f ∘ v i) y) z
    rw [fderiv_fun_sub hdu hdv, fderiv_fun_sub (hfu.comp z hdu) (hfv.comp z hdv),
      fderiv_comp z hfu hdu, fderiv_comp z hfv hdv]
    ext a
    simp only [L,Function.comp_apply,ContinuousLinearMap.compL_apply,
      _root_.add_apply,_root_.sub_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel

end Curvature.Initial.OverlapCoefficients
