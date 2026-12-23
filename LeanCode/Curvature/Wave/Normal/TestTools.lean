import Curvature.Wave.Normal.Classical
import Curvature.Wave.Normal.WeakSystem

/-!
# The normal wave operator on test functions

For `st:fd160-1:cone-wave`. The symmetry of `h^{ij}` makes `ρ□` its own transpose, so
`(ρ□u)(φ) = u(∂_i(h^{ij}∂_jφ) - ∂_t(μ∂_tφ))` for a distribution u and a test φ. On the open set
the partials of a differentiable function within the strip are its ordinary partials. A function
which is smooth on the open set and vanishes off a compact subset is a test.
-/

open Filter Matrix Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology
noncomputable section

namespace Curvature.Wave.Normal

open Restart.Completed (mulTest mulTest_apply mulDist mulDist_apply test_deriv)

section Tests

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Opens V}

theorem test_off (φ : 𝓓(O, ℝ)) {x : V} (hx : x ∉ O) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)

/-- Tests on O are determined by their values on O. -/
theorem test_eq {φ ψ : 𝓓(O, ℝ)} (h : ∀ x ∈ O, φ x = ψ x) : φ = ψ := by
  ext x
  by_cases hx : x ∈ O
  · exact h x hx
  · rw [test_off φ hx,test_off ψ hx]

open Classical in
/-- The test function with the values of f on O, for f smooth on O and zero off a compact K. -/
def mkTest (O : Opens V) (f : V → ℝ) (hf : ContDiffOn ℝ ∞ f O) {K : Set V} (hK : IsCompact K)
    (hKO : K ⊆ O) (hz : ∀ x ∈ O, x ∉ K → f x = 0) : 𝓓(O, ℝ) :=
  have h₀ : ∀ x, x ∉ K → (if x ∈ O then f x else 0) = 0 := fun x hx => by
    split_ifs with h
    · exact hz x h hx
    · rfl
  ⟨fun x => if x ∈ O then f x else 0,by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ O
    · refine (hf.contDiffAt (O.isOpen.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [O.isOpen.mem_nhds hx] with y hy using if_pos hy
    · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKO h)] with y hy
      exact h₀ y hy,
    HasCompactSupport.intro hK h₀,
    (closure_minimal (Function.support_subset_iff'.mpr h₀) hK.isClosed).trans hKO⟩

theorem mkTest_apply {f : V → ℝ} {hf : ContDiffOn ℝ ∞ f O} {K : Set V} {hK : IsCompact K}
    {hKO : K ⊆ O} {hz : ∀ x ∈ O, x ∉ K → f x = 0} {x : V} (hx : x ∈ O) :
    mkTest O f hf hK hKO hz x = f x := if_pos hx

theorem mkTest_ne {f : V → ℝ} {hf : ContDiffOn ℝ ∞ f O} {K : Set V} {hK : IsCompact K}
    {hKO : K ⊆ O} {hz : ∀ x ∈ O, x ∉ K → f x = 0} {x : V}
    (hx : mkTest O f hf hK hKO hz x ≠ 0) : x ∈ K ∧ x ∈ O := by
  have h : x ∈ O := by_contra fun h => hx (if_neg h)
  exact ⟨by_contra fun h' => hx ((if_pos h).trans (hz x h h')),h⟩

end Tests

section Interior

variable {a b : ℝ} {O : Opens (Point 3)} (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point 3 → E} {p : Point 3}
include hO

theorem interior_timeD (hp : p ∈ O) (hf : DifferentiableAt ℝ f p) :
    timeD a b f p = fderiv ℝ f p (direction (d := 3) 0) := by
  have hm := NormalMetric.interior_part (O := O) hO hp
  have hp' : p ∈ part a b (univ : Set (Point 3)) := mem_of_mem_nhds hm
  have h := (time_has isOpen_univ hp' hf.hasFDerivAt.hasFDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc ((hO hp).1.1.trans (hO hp).1.2) _ hp'.1.1)
  exact h

theorem interior_dx (hp : p ∈ O) (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    dx f i p = fderiv ℝ f p (direction i.succ) :=
  (space_has isOpen_univ (mem_of_mem_nhds (NormalMetric.interior_part (O := O) hO hp))
    hf.hasFDerivAt.hasFDerivWithinAt _).deriv

end Interior

namespace NormalMetric

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {O : Opens (Point 3)}
  (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator `ρ□` on tests. -/
def flowTest (φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ) :=
  (∑ i : Fin 3, ∑ j : Fin 3, ∂_{direction (d := 3) i.succ} (mulTest (N.smooth_h' hO i j)
    (∂_{direction (d := 3) j.succ} φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ))) -
  ∂_{direction (d := 3) 0} (mulTest (N.smooth_μ' hO) (∂_{direction (d := 3) 0} φ : 𝓓(O, ℝ)) :
    𝓓(O, ℝ))

theorem flowTest_apply (φ : 𝓓(O, ℝ)) {p : Point 3} (hp : p ∈ O) :
    N.flowTest hO φ p = N.flow φ p := by
  have hd {f : Point 3 → ℝ} (hf : ContDiffOn ℝ ∞ f O) : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have ht (q : Point 3) (hq : q ∈ O) :
      timeD a b φ q = (∂_{direction (d := 3) 0} φ : 𝓓(O, ℝ)) q := by
    rw [test_deriv,interior_timeD hO hq (φ.contDiff.differentiable (by simp) q)]
  have hx (j : Fin 3) (q : Point 3) (hq : q ∈ O) :
      dx φ j q = (∂_{direction (d := 3) j.succ} φ : 𝓓(O, ℝ)) q := by
    rw [test_deriv,interior_dx hO hq (φ.contDiff.differentiable (by simp) q)]
  have hO' : O ≤ O := le_rfl
  have hn : (O : Set (Point 3)) ∈ 𝓝 p := O.isOpen.mem_nhds hp
  have hs (i j : Fin 3) : ContDiffOn ℝ ∞ (fun q => N.h q i j • dx φ j q) O := by
    refine (N.smooth_h' hO i j).smul ?_
    exact (∂_{direction (d := 3) j.succ} φ : 𝓓(O, ℝ)).contDiff.contDiffOn.congr (hx j)
  have hm : ContDiffOn ℝ ∞ (fun q => N.μ q • timeD a b φ q) O := by
    refine (N.smooth_μ' hO).smul ?_
    exact (∂_{direction (d := 3) 0} φ : 𝓓(O, ℝ)).contDiff.contDiffOn.congr ht
  have e₁ : (∂_{direction (d := 3) 0} (mulTest (N.smooth_μ' hO)
      (∂_{direction (d := 3) 0} φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ)) : 𝓓(O, ℝ)) p =
        timeD a b (fun q => N.μ q • timeD a b φ q) p := by
    rw [test_deriv,interior_timeD hO hp (hd hm)]
    refine congrArg (fun L : Point 3 →L[ℝ] ℝ => L _) (EventuallyEq.fderiv_eq ?_)
    filter_upwards [hn] with q hq
    rw [mulTest_apply,ht q hq,smul_eq_mul]
  have e₂ (i : Fin 3) : (∑ j : Fin 3, (∂_{direction (d := 3) i.succ} (mulTest (N.smooth_h' hO i j)
      (∂_{direction (d := 3) j.succ} φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ)) : 𝓓(O, ℝ)) p) =
        dx (fun q => ∑ j, N.h q i j • dx φ j q) i p := by
    rw [interior_dx hO hp (hd (ContDiffOn.sum fun j _ => hs i j)),
      fderiv_fun_sum fun j _ => hd (hs i j),_root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [test_deriv]
    refine congrArg (fun L : Point 3 →L[ℝ] ℝ => L _) (EventuallyEq.fderiv_eq ?_)
    filter_upwards [hn] with q hq
    rw [mulTest_apply,hx j q hq,smul_eq_mul]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ∂_{direction (d := 3) i.succ}
      (mulTest (N.smooth_h' hO i j) (∂_{direction (d := 3) j.succ} φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ)) :
        𝓓(O, ℝ)) p = ∑ i : Fin 3, ∑ j : Fin 3, (∂_{direction (d := 3) i.succ}
      (mulTest (N.smooth_h' hO i j) (∂_{direction (d := 3) j.succ} φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ)) :
        𝓓(O, ℝ)) p := by
    simp only [FunLike.coe_sum,Finset.sum_apply]
  unfold flowTest flow
  rw [FunLike.coe_sub,Pi.sub_apply,hsum,e₁]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => e₂ i)

/-- The operator `ρ□` is its own transpose. -/
theorem divergence_apply (u : 𝓓'(O, F)) (φ : 𝓓(O, ℝ)) :
    (N.metricOn hO).divergence u φ = u (N.flowTest hO φ) := by
  have h₀ (T : 𝓓'(O, F)) (v : Point 3) (χ : 𝓓(O, ℝ)) :
      (∂_{v} T : 𝓓'(O, F)) χ = -T (∂_{v} χ : 𝓓(O, ℝ)) := by
    rw [Distribution.lineDerivOp_apply_apply,map_neg]
  have h₁ : (∂_{direction (d := 3) 0} (mulDist (N.smooth_μ' hO)
      (∂_{direction (d := 3) 0} u : 𝓓'(O, F))) : 𝓓'(O, F)) φ =
        u (∂_{direction (d := 3) 0} (mulTest (N.smooth_μ' hO)
          (∂_{direction (d := 3) 0} φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ))) := by
    rw [h₀,mulDist_apply,h₀,neg_neg]
  have h₂ (i : Fin 3) : (∂_{direction (d := 3) i.succ} (∑ j : Fin 3, mulDist (N.smooth_h' hO i j)
      (∂_{direction (d := 3) j.succ} u : 𝓓'(O, F)) : 𝓓'(O, F)) : 𝓓'(O, F)) φ =
        ∑ j : Fin 3, u (∂_{direction (d := 3) j.succ} (mulTest (N.smooth_h' hO j i)
          (∂_{direction (d := 3) i.succ} φ : 𝓓(O, ℝ)) : 𝓓(O, ℝ))) := by
    rw [h₀,_root_.sum_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulDist_apply,h₀,neg_neg]
    refine congrArg (fun ψ : 𝓓(O, ℝ) => u (∂_{direction (d := 3) j.succ} ψ))
      (test_eq fun p hp => ?_)
    rw [mulTest_apply,mulTest_apply]
    exact congrArg (· * _) ((N.h_symm (sub_strip hO hp)).apply j i)
  rw [N.divergence_eq hO]
  change -((∂_{direction (d := 3) 0} (mulDist (N.smooth_μ' hO)
      (∂_{direction (d := 3) 0} u : 𝓓'(O, F))) : 𝓓'(O, F)) φ) +
    (∑ i : Fin 3, (∂_{direction (d := 3) i.succ} (∑ j : Fin 3, mulDist (N.smooth_h' hO i j)
      (∂_{direction (d := 3) j.succ} u : 𝓓'(O, F)) : 𝓓'(O, F)) : 𝓓'(O, F))) φ = _
  rw [_root_.sum_apply,h₁,Finset.sum_congr rfl fun i _ => h₂ i,Finset.sum_comm]
  unfold flowTest
  rw [map_sub]
  simp only [map_sum]
  abel

end NormalMetric
end Curvature.Wave.Normal
