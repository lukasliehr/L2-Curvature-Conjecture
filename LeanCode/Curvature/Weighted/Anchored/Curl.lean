import Curvature.Weighted.Anchored.Weak

/-!
# Recovering curl and divergence from the solved second-order system

The weak Laplacian vanishes for each skew part of the Jacobian and
for the divergence of the full flux. All these real functions are
in H¹, so the scalar uniqueness argument applies on the whole space.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis HasWeakDeriv)

variable {U Z : X → X}

theorem testedLap_add {f g : X → ℝ} (hf : First f) (hg : First g) (φ : Test) :
    testedLap (f+g) φ = testedLap f φ + testedLap g φ := by
  simp only [testedLap,pairing_add hf.integrable hg.integrable,Finset.sum_add_distrib]

theorem testedLap_neg (f : X → ℝ) (φ : Test) :
    testedLap (-f) φ = -testedLap f φ := by
  simp only [testedLap,pairing_neg,Finset.sum_neg_distrib]

theorem testedLap_sum (u : Fin 3 → X → ℝ) (hu : ∀ i, First (u i)) (φ : Test) :
    testedLap (fun x => ∑ i, u i x) φ = ∑ i, testedLap (u i) φ := by
  simp only [testedLap,pairing_sum u (fun i => (hu i).integrable)]
  rw [Finset.sum_comm]

theorem gradient_entry (hU : MemA U) (i j : Fin 3) :
    (fun x => gradient ⊤ U x i j) =ᵐ[volume] partial₁ (entry U j) i := by
  rw [← vol_top]
  exact ((hU.1.first_weak i).postcomp (EuclideanSpace.proj j : X →L[ℝ] ℝ)).unique
    (first_weak (vec_mem.mp hU j) i)

theorem WeakEquation.curl (h : WeakEquation U Z) (hU : MemA U) : CurlFree U := by
  intro i j
  have hm (i j) := first_mem (vec_mem.mp hU j) i
  have hd (i j) := first_weak (vec_mem.mp hU j) i
  have hz : partial₁ (entry U j) i + -partial₁ (entry U i) j =ᵐ[volume] 0 := by
    apply ((hm i j).add (hm j i).neg).harmonic_zero
    intro φ
    rw [testedLap_add (hm i j) (hm j i).neg,testedLap_neg,
      testedLap_partial (hd i j),testedLap_partial (hd j i),
      show testedLap (fun x => U x j) (dTest i φ) = _ from h j _,
      show testedLap (fun x => U x i) (dTest j φ) = _ from h i _,
      commute i j,neg_neg,neg_add_cancel]
  filter_upwards [hz,gradient_entry hU i j,gradient_entry hU j i] with x hx h₁ h₂
  exact h₁.trans ((sub_eq_zero.mp (by simpa only [sub_eq_add_neg,Pi.add_apply,Pi.neg_apply,
    Pi.zero_apply] using hx)).trans h₂.symm)

theorem WeakEquation.div_zero (h : WeakEquation U Z) (hU : MemA U) (hZ : MemA Z) :
    div U + div Z =ᵐ[volume] 0 := by
  apply ((div_mem hU).add (div_mem hZ)).harmonic_zero
  intro φ
  rw [testedLap_add (div_mem hU) (div_mem hZ)]
  have he : testedLap (div U) φ = -testedLap (div Z) φ := by
    rw [show div U = (fun x => ∑ i, partial₁ (entry U i) i x) from rfl,
      testedLap_sum (fun i => partial₁ (entry U i) i) (fun i => first_mem (vec_mem.mp hU i) i),
      testedLap,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : HasWeakDeriv volume ⊤ [axis i] (entry U i) (partial₁ (entry U i) i) :=
      first_weak (vec_mem.mp hU i) i
    rw [testedLap_partial hd,h i]
  rw [he,neg_add_cancel]

theorem WeakEquation.noDiv (h : WeakEquation U Z) (hU : MemA U) (hZ : MemA Z) :
    NoDiv (U+Z) := by
  intro φ
  have hz := pairing_congr (h.div_zero hU hZ) φ
  rw [pairing_add (div_mem hU).integrable (div_mem hZ).integrable,div_pair hU,div_pair hZ,
    ← neg_add,show pairing 0 φ = 0 by simp [pairing],neg_eq_zero,← Finset.sum_add_distrib] at hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  have h₁ : LocallyIntegrable (entry U i) :=
    locallyIntegrableOn_univ.mp (vec_mem.mp hU i).1.localL2.locallyIntegrable
  have h₂ : LocallyIntegrable (entry Z i) :=
    locallyIntegrableOn_univ.mp (vec_mem.mp hZ i).1.localL2.locallyIntegrable
  rw [← pairing_add h₁ h₂,pairing]
  simp only [dTest_apply]
  rfl

theorem NoDiv.congr (h : NoDiv U) (he : U =ᵐ[volume] Z) : NoDiv Z := by
  intro φ
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h φ)
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem NoDiv.add_constant (h : NoDiv U) (hu : LocallyIntegrable U) (e : X) :
    NoDiv (fun x => e + U x) := by
  intro φ
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h φ)
  have hc : HasWeakDeriv volume ⊤ [axis i] (fun _ => e i) 0 :=
    (Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume)
      (contDiffOn_const (c := e i)) (axis i)).congr EventuallyEq.rfl
        (.of_forall fun x => by simp)
  have hz := pairing_partial hc φ
  rw [show pairing 0 φ = 0 by simp [pairing],eq_comm,neg_eq_zero] at hz
  have h₁ : LocallyIntegrable (fun _ : X => e i) := locallyIntegrableOn_univ.mp hc.source
  have h₂ : LocallyIntegrable (entry U i) :=
    locallyIntegrableOn_univ.mp ((EuclideanSpace.proj i : X →L[ℝ] ℝ).locallyIntegrableOn_comp (hu.locallyIntegrableOn _))
  have he := pairing_add h₁ h₂ (dTest i φ)
  rw [hz,zero_add] at he
  simp only [pairing,dTest_apply] at he
  exact he

end Curvature.Weighted.Anchored
