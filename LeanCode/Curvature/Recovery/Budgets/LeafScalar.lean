import Curvature.LeafHessian.Result
import Curvature.LowReference.LowEstimates
import Curvature.Recovery.Budgets.LeafWeak

/-!
# The scalar estimates on a leaf from one chart and one frame

For Lemma `st:fd179-1:leaf`. A leaf with the data of `st:fm172-1:hessian-data` in the Cartesian
chart, whose rotation array has `L³` norm at most one, satisfies field (c) of `st:fd179-1:low`. The
constant depends only on `K_ℓ`. The Sobolev inequalities and the energy identity come from
`st:a25-leaf-inverse:sobolev`, the weak gradient clauses from `st:a25-leaf-inverse:inverse` with
`r = 2`, `p = 2, 3` and `σ = 0, 1`, and the smooth Hessian clauses from
`st:a25-leaf-inverse:hessians` with `h = Δu`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.Budgets

open Elliptic.Flat (exponents source source_values)
open Green (Covector WeakDifferential covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian
open LeafInverse
open LowReference (LeafEstimates)
open Optical.Lapse (cartesian)

local notation "S₃" => 𝓘(ℝ,X)

/-! ### The constant -/

/-- The constant of the scalar estimates on a leaf. It depends only on `K_ℓ`. -/
def leafConstant (K : ℝ) : ℝ := leafCost 2 + inverseCost 2 + hessianCost K

section Constant

variable {K : ℝ} (hK : 0 ≤ K)
include hK

theorem leafConstant_bounds : leafCost 2 ≤ leafConstant K ∧ inverseCost 2 ≤ leafConstant K ∧
    hessianCost K ≤ leafConstant K := by
  have h₁ := leafCost_ge_one one_le_two
  have h₂ := inverseCost_ge_one 2
  have h₃ := hessianCost_ge_one hK
  unfold leafConstant
  exact ⟨by linarith,by linarith,by linarith⟩

theorem leafConstant_ge_one : 1 ≤ leafConstant K :=
  (leafCost_ge_one one_le_two).trans (leafConstant_bounds hK).1

end Constant

theorem constant_mono {a c : ℝ} (h : a ≤ c) {x y : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal a * y) :
    x ≤ ENNReal.ofReal c * y :=
  hx.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)

theorem ofReal_six_fifths : ENNReal.ofReal (6/5) = 6/5 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

/-! ### The estimates -/

variable {b : BilinearField S₃ X} (hb : IsRiemannian S₃ b) (F : LeafInverse.Frame b)
  {R K γ β : ℝ} {N : ℝ → ℝ}

section Sobolev

variable (hd : HessianData cartesian F hb R K γ β) {u : X → ℝ} {q : Covector X}
include hd

/-- The embeddings at `p = 2` and `p = 3/2` for functions with some finite norm. -/
theorem leaf_embedding (hu : WeakDifferential hb univ u q) {s : ℝ≥0∞} (hs : 1 ≤ s) (ht : s ≠ ⊤)
    (hm : MemLp u s (volumeMeasure hb)) :
    (MemLp (covectorLength b q) 2 (volumeMeasure hb) → eLpNorm u 6 (volumeMeasure hb) ≤
      ENNReal.ofReal (leafCost 2) * eLpNorm (covectorLength b q) 2 (volumeMeasure hb)) ∧
    (MemLp (covectorLength b q) (3/2) (volumeMeasure hb) → eLpNorm u 3 (volumeMeasure hb) ≤
      ENNReal.ofReal (leafCost 2) * eLpNorm (covectorLength b q) (3/2) (volumeMeasure hb)) := by
  have hk {p : ℝ} (hp : p ∈ gradientExponents) : (2:ℝ)^4 * gainCost p ≤ leafCost 2 :=
    (mul_le_mul_of_nonneg_left (gainCost_le hp) (by norm_num)).trans (gain_le one_le_two)
  have e₃ : ENNReal.ofReal 3 = 3 := ENNReal.ofReal_ofNat 3
  refine ⟨fun hq => constant_mono (hk (Or.inl rfl))
    (leaf_six cartesian one_le_two hd.comparable hu hq hs ht hm).2,fun hq => ?_⟩
  have h := (leaf_sobolev cartesian one_le_two hd.comparable (p := 3/2) (by norm_num) (by norm_num)
    hu (by rwa [ofReal_three_halves]) hs ht hm).2
  rw [gain_values.2.1,ofReal_three_halves,e₃] at h
  exact constant_mono (hk (Or.inr (Or.inl rfl))) h

/-- The inhomogeneous bound of the supremum. -/
theorem leaf_bounded (hu : WeakDifferential hb univ u q) (h₆ : MemLp u 6 (volumeMeasure hb))
    (hq : MemLp (covectorLength b q) 6 (volumeMeasure hb)) :
    eLpNorm u ⊤ (volumeMeasure hb) ≤ ENNReal.ofReal (leafCost 2) *
      (eLpNorm (covectorLength b q) 6 (volumeMeasure hb) + eLpNorm u 6 (volumeMeasure hb)) :=
  ((sobolev_leaf cartesian hb one_le_two hd.comparable).2.1 u q hu h₆ hq).2

end Sobolev

section Gradient

variable (ht : Tolerances N γ β) (hd : HessianData cartesian F hb R K γ β)
  (hA : eLpNorm (F.rotationSize hb) 3 (volumeMeasure hb) ≤ 1)
include ht hd hA

/-- The weak gradient clauses with `r = 2` and `p = 2, 3`, for both forms of the divergence. -/
theorem leaf_gradient {p r : ℝ≥0∞} (hp : p = 2 ∧ r = 6/5 ∨ p = 3 ∧ r = 3/2) {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 1) {v : X → ℝ} {q : Covector X} (hv : WeakDifferential hb univ v q)
    (h₂ : MemLp (covectorLength b q) 2 (volumeMeasure hb)) {f : X → ℝ} {Y : X → X}
    (hf : MemLp f r (volumeMeasure hb)) (hY : MemLp Y p (volumeMeasure hb))
    (he : LeafEquation F hb σ q f Y) :
    eLpNorm (covectorLength b q) p (volumeMeasure hb) ≤ ENNReal.ofReal (inverseCost 2) *
      (eLpNorm f r (volumeMeasure hb) + eLpNorm Y p (volumeMeasure hb)) := by
  have e₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have e₃ : ENNReal.ofReal 3 = 3 := ENNReal.ofReal_ofNat 3
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := (leaf_inverse_weak cartesian F hb one_le_two hd.comparable ht.margin_le hd.flux_le hσ
      (fun _ => hA) (p := 2) (r := 2) (by simp [exponents]) (by simp [exponents])
      (by rwa [source_values.2.1,ofReal_six_fifths]) (by rwa [e₂]) hv (by rwa [e₂]) he).2
    rwa [e₂,source_values.2.1,ofReal_six_fifths] at h
  · have h := (leaf_inverse_weak cartesian F hb one_le_two hd.comparable ht.margin_le hd.flux_le hσ
      (fun _ => hA) (p := 3) (r := 2) (by simp [exponents]) (by simp [exponents])
      (by rwa [source_values.2.2.1,ofReal_three_halves]) (by rwa [e₃]) hv (by rwa [e₂]) he).2
    rwa [e₃,source_values.2.2.1,ofReal_three_halves] at h

/-- The bound `‖du‖_{2∩3} ≤ C (‖Δu‖_{6/5} + ‖Δu‖_{3/2})` without a vector input. -/
theorem leaf_gradient_meet {u : X → ℝ} {q : Covector X} {f : X → ℝ}
    (hu : WeakDifferential hb univ u q) (h₂ : MemLp (covectorLength b q) 2 (volumeMeasure hb))
    (hf : MemLp f (6/5) (volumeMeasure hb)) (he : LeafEquation F hb 0 q f 0)
    (hf' : MemLp f (3/2) (volumeMeasure hb)) :
    eLpNorm (covectorLength b q) 2 (volumeMeasure hb) +
        eLpNorm (covectorLength b q) 3 (volumeMeasure hb) ≤
      ENNReal.ofReal (inverseCost 2) *
        (eLpNorm f (6/5) (volumeMeasure hb) + eLpNorm f (3/2) (volumeMeasure hb)) := by
  have h₃ := leaf_gradient hb F ht hd hA (Or.inl ⟨rfl,rfl⟩) (Or.inl rfl) hu h₂ hf MemLp.zero he
  have h₄ := leaf_gradient hb F ht hd hA (Or.inr ⟨rfl,rfl⟩) (Or.inl rfl) hu h₂ hf' MemLp.zero he
  rw [eLpNorm_zero,add_zero] at h₃ h₄
  exact (add_le_add h₃ h₄).trans_eq (mul_add _ _ _).symm

/-- Field (c) of `st:fd179-1:low` on a leaf with the data of `st:fm172-1:hessian-data` in the
Cartesian chart. -/
theorem leafEstimates_of_chart : LeafEstimates hb F (leafConstant K) := by
  have hK : 0 ≤ K := zero_le_one.trans hd.bound
  obtain ⟨k₁,k₂,k₃⟩ := leafConstant_bounds hK
  have hw {u : X → ℝ} (hu : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ u) := classical_differential hb hu
  have hs {u : X → ℝ} (hu : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ u) := hessian_estimates cartesian F hb ht hd hu
  have hW := weakSobolev_leaf hb one_le_two
    (Optical.Lapse.cartesian_metric b ▸ hd.comparable : MetricWeights.Comparable b 2)
  exact
  { bounds :=
    { sobolev v q hv hm hq := constant_mono k₁ (hm.elim
        (fun h => (leaf_embedding hb F hd hv (by norm_num) (by norm_num) h).1 hq)
        (fun h => (leaf_embedding hb F hd hv (by norm_num) (by norm_num) h).1 hq))
      gradient p r hp σ hσ v q hv _ hq f Y hf hY he :=
        constant_mono k₂ (leaf_gradient hb F ht hd hA hp hσ hv hq hf hY he)
      second u hu _ hq _ := constant_mono k₃ (le_self_add.trans ((hs hu).1 hq))
      hessian v hv hq hl := constant_mono k₃ (le_add_self.trans ((hs hv).2.2 hq hl)) }
    sobolev :=
    { embedding p r hp u hu hq hm := by
        obtain ⟨s,h₁,h₂,h₃⟩ := hm
        rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact constant_mono k₁ ((leaf_embedding hb F hd (hw hu) h₁ h₂.ne h₃).1 hq)
        · exact constant_mono k₁ ((leaf_embedding hb F hd (hw hu) h₁ h₂.ne h₃).2 hq)
      bounded u hu h₆ hq := constant_mono k₁ (leaf_bounded hb F hd (hw hu) h₆ hq) }
    second u hu _ hq hl := constant_mono k₃
      (((le_self_add.trans le_self_add).trans ((hs hu).2.1 hq hl)).trans
        (mul_le_mul_right le_self_add _))
    cap :=
    { embedding u hu hm hq := by
        obtain ⟨s,h₁,h₂,h₃⟩ := hm
        exact constant_mono k₁ ((leaf_embedding hb F hd (hw hu) h₁ h₂.ne h₃).1 hq)
      bounded u hu h₆ hq := constant_mono k₁
        ((leaf_bounded hb F hd (hw hu) h₆ hq).trans_eq (congrArg _ (add_comm _ _)))
      second u hu _ hq hl := constant_mono k₃
        ((le_self_add.trans le_self_add).trans ((hs hu).2.1 hq hl)) }
    weak :=
    { embedding w D h hm hD := constant_mono k₁ (hW.embedding w D h hm hD)
      bounded w D h hm hD := constant_mono k₁ (hW.bounded w D h hm hD) }
    energy u q f hu h₆ h₂ hf he := energy_identity cartesian one_le_two hd.comparable hu h₆ h₂ hf
      ((leafEquation_scalar F hb 0 q f).mp he)
    gradient u q f hu _ h₂ hf he hf' :=
      constant_mono k₂ (leaf_gradient_meet hb F ht hd hA hu h₂ hf he hf') }

end Gradient

variable {hb F} in
/-- Field (c) of `st:fd179-1:low` holds with every larger constant. -/
theorem leafEstimates_mono {K' : ℝ} (h : K ≤ K') (H : LeafEstimates hb F K) :
    LeafEstimates hb F K' where
  bounds :=
  { sobolev v q hv hm hq := constant_mono h (H.bounds.sobolev v q hv hm hq)
    gradient p r hp σ hσ v q hv h₆ hq f Y hf hY he :=
      constant_mono h (H.bounds.gradient p r hp σ hσ v q hv h₆ hq f Y hf hY he)
    second u hu h₆ hq hl := constant_mono h (H.bounds.second u hu h₆ hq hl)
    hessian v hv hq hl := constant_mono h (H.bounds.hessian v hv hq hl) }
  sobolev :=
  { embedding p r hp u hu hq hm := constant_mono h (H.sobolev.embedding p r hp u hu hq hm)
    bounded u hu h₆ hq := constant_mono h (H.sobolev.bounded u hu h₆ hq) }
  second u hu h₆ hq hl := constant_mono h (H.second u hu h₆ hq hl)
  cap :=
  { embedding u hu hm hq := constant_mono h (H.cap.embedding u hu hm hq)
    bounded u hu h₆ hq := constant_mono h (H.cap.bounded u hu h₆ hq)
    second u hu h₆ hq hl := constant_mono h (H.cap.second u hu h₆ hq hl) }
  weak :=
  { embedding w D hw hm hD := constant_mono h (H.weak.embedding w D hw hm hD)
    bounded w D hw hm hD := constant_mono h (H.weak.bounded w D hw hm hD) }
  energy := H.energy
  gradient u q f hu h₆ h₂ hf he hf' := constant_mono h (H.gradient u q f hu h₆ h₂ hf he hf')

end Curvature.Recovery.Budgets
