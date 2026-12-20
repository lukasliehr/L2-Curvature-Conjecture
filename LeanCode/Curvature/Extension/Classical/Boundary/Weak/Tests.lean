import Curvature.Extension.Classical.Translation.Basic
import Curvature.Measure.TestConvolution
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Translation derivatives as weak derivatives on the entire space

Part 8, Proposition 42.9 (`st:classical-extension:smooth`). Use the
continuous test maps of the original weighted graph, transported to the
chosen layout. After changing variables the parameter dependence is
entirely in a reflected compact test. Its derivative gives exactly the
sign in the weak equation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Weighted Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s n : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}

private def original (L : Layout s ι) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : ℝ) :
    Space L E ν →L[ℝ] Weighted.Hs ℝ E ⊤ s ν :=
  (changeLayout L E ν).symm.toLinearMap.mkContinuous (backConstant s ν) fun u ↦ by
    obtain ⟨v, rfl⟩ := (changeLayout L E ν).surjective u
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have h := (jetMap_antilipschitz L E ν).le_mul_dist v 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    exact h

def testAction (L : Layout s ι) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : ℝ) (φ : 𝓓((⊤ : Region), ℝ)) :
    Space L E ν →L[ℝ] E :=
  let π := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : JetIndex s ↦ Slot ⊤ E) (zeroIndex s)).comp
    (graph ℝ E ⊤ s ν).subtypeL
  (testMap ℝ ν 0 φ).comp (π.comp (original L E ν))

theorem testAction_apply (φ : 𝓓((⊤ : Region), ℝ)) (u : Space L E ν) :
    testAction L E ν φ u = ∫ x, φ x • u.repr x := by
  let v := (changeLayout L E ν).symm u
  change testMap ℝ ν 0 φ (v.val (zeroIndex s)) = _
  rw [testMap_apply, Opens.coe_top, setIntegral_univ]
  rfl

omit [CompleteSpace E] in
private theorem translated_test {f : X → E} (hf : LocallyIntegrable f)
    (φ : 𝓓((⊤ : Region), ℝ)) (v : Fin n → X) :
    iteratedFDeriv ℝ n (fun h ↦ ∫ x, φ x • f (x+h)) 0 v =
      ((-1 : ℝ) ^ n) • ∫ y, testD (List.ofFn v) φ y • f y := by
  let κ := fun z : X ↦ φ (-z)
  have hc : ContDiff ℝ ∞ κ := φ.contDiff.comp contDiff_neg
  have hk : HasCompactSupport κ := φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg X)
  let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let g := fun h : X ↦ ∫ y, B (f y) (κ (h-y))
  have he : (fun h ↦ ∫ x, φ x • f (x+h)) = g := by
    funext h
    change _ = ∫ y, φ (-(h-y)) • f y
    rw [← integral_add_right_eq_self (fun y ↦ φ (-(h-y)) • f y) h]
    simp
  obtain ⟨-, hg, hd⟩ := test_convolution B hf hc hk
  have h₁ : directional (List.ofFn v) g 0 = iteratedFDeriv ℝ n g 0 v :=
    directional_eq_iteratedFDeriv isOpen_univ
      (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffOn le_rfl v (mem_univ _)
  have h₂ : directional (List.ofFn v) κ =
      fun z ↦ (-1:ℝ) ^ n * testD (List.ofFn v) φ (-z) := by
    rw [← directional_testD]
    simpa only [neg_one_smul, zero_add, List.length_ofFn] using!
      directional_affine φ.contDiff (List.ofFn v) 0 (-1)
  rw [he, ← h₁]
  refine (hd (List.ofFn v) 0).2.trans ?_
  change (∫ y, directional (List.ofFn v) κ (0-y) • f y) = _
  simp_rw [h₂, zero_sub, neg_neg, mul_smul, integral_smul]

variable {u : Space L E ν} {F : X → Space L E ν}

/-- The parameter derivative is a class in the same weighted space.
Its representative is the distributional derivative on the whole space. -/
theorem translation_weak_deriv (hF : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ h in 𝓝 0, (F h).repr =ᵐ[volume] translate h u.repr) (v : Fin n → X) :
    HasWeakDeriv volume ⊤ (List.ofFn v) u.repr (iteratedFDeriv ℝ n F 0 v).repr := by
  have hu := u.mem.1.localL2.locallyIntegrable
  refine ⟨hu, (Space.mem _).1.localL2.locallyIntegrable, fun φ ↦ ?_⟩
  let T := testAction L E ν φ
  have ha : T ∘ F =ᶠ[𝓝 0] fun h ↦ ∫ x, φ x • u.repr (x+h) := by
    filter_upwards [he] with h hh
    rw [Function.comp_apply, show T = _ from rfl, testAction_apply]
    apply integral_congr_ae
    filter_upwards [hh] with x hx using congrArg (φ x • ·) hx
  have hb := congrArg (fun A : X [×n]→L[ℝ] E ↦ A v)
    (ha.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  rw [T.iteratedFDeriv_comp_left hF (ENat.natCast_le_of_coe_top_le_withTop le_rfl n),
    translated_test (locallyIntegrableOn_univ.mp hu)] at hb
  rw [List.length_ofFn, ← testAction_apply]
  exact hb

theorem translation_weak (hF : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ h in 𝓝 0, (F h).repr =ᵐ[volume] translate h u.repr) (σ : Fin n → Fin 3) :
    HasWeakPartial ⊤ (Weighted.multiplicity σ) u.repr
      (iteratedFDeriv ℝ n F 0 (axis ∘ σ)).repr := by
  have h := translation_weak_deriv hF he (axis ∘ σ)
  rw [← List.map_ofFn] at h
  exact h.perm (directions_perm σ)

end Curvature.Extension.Classical.Boundary
