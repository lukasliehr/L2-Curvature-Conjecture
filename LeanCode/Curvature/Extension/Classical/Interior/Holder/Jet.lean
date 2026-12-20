import Curvature.Extension.Classical.Interior.Holder.Field

/-!
# Pointwise bounds for the correction and its derivatives

On a ball in the agreement set, a directional jet and its three derivatives
are controlled by four possibly different whole-space representatives.
The Morrey estimate at exponent six turns those four L⁶ bounds into a
uniform pointwise bound on the jet.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Interior.Holder

open Sobolev Curvature.Extension.Ball.Density

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m n : ℕ} {σ : Fin n → X} {v : X → V} {x : X}
private theorem smoothOrder (n : ℕ) : (∞ : ℕ∞ω) + ↑n ≤ (∞ : ℕ∞ω) := by
  exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤)


theorem jet_contDiffAt (hv : ContDiffAt ℝ ∞ v x) (σ : Fin n → X) :
    ContDiffAt ℝ ∞ (jet σ v) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ X) V σ).contDiff.contDiffAt.comp x
    (hv.iteratedFDeriv_right (smoothOrder n))

theorem jet_step (hv : ContDiffAt ℝ ∞ v x) (σ : Fin n → X) (w : X) :
    fderiv ℝ (jet σ v) x w = jet (Fin.cons w σ) v x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n v) x :=
    (hv.iteratedFDeriv_right (smoothOrder n)).differentiableAt (by simp)
  rw [jet, hd.iteratedFDeriv_succ_apply_left', Fin.cons_zero, Fin.tail_cons]
  rfl

theorem unit_cons (hσ : UnitDirections σ) (i : Fin 3) : UnitDirections (Fin.cons (axis i) σ) := by
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa only [Fin.cons_succ] using hσ j

variable {u : X → CorrectionValue} {H : Set X} {B R : ℝ} {C : ℕ → ℝ} {E : ℝ}

theorem jet_gradient_bound (hv : ContDiff ℝ ∞ u) (hσ : UnitDirections σ)
    (ht : Controls H (n+1) u B) (hR : ball x R ⊆ H) :
    eLpNorm (classicalGradient (jet σ u)) 6 (volume.restrict (ball x R)) ≤
      ENNReal.ofReal (3 * (fieldConstant * B)) := by
  have hc : ContDiff ℝ ∞ (jet σ u) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ jet_contDiffAt hv.contDiffAt σ
  have hh (i : Fin 3) : Continuous fun y ↦ classicalGradient (jet σ u) y i :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  apply (eLpNorm_gradient_le_sum (G := classicalGradient (jet σ u)) (by norm_num)
    (fun i ↦ (hh i).aestronglyMeasurable)).trans
  calc
    _ ≤ ∑ _ : Fin 3, ENNReal.ofReal (fieldConstant * B) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have he : (fun y ↦ classicalGradient (jet σ u) y i) =
          jet (Fin.cons (axis i) σ) u := funext fun _ ↦ jet_step hv.contDiffAt σ _
      rw [he]
      exact local_six (ht _ (unit_cons hσ i)) hR
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]; simp [nsmul_eq_mul]

def ballConstant (R : ℝ) :=
  max (Morrey.unitVolume 3 ^ (-1 / 6 : ℝ)) (Morrey.constant 3 6) *
    (Cutoff.standard 3).M₁ R 6

theorem ballConstant_nonneg (hR : 0 < R) : 0 ≤ ballConstant R := by
  have hu := Morrey.unitVolume_pos 3
  exact mul_nonneg (le_trans (by positivity) (le_max_left _ _))
    ((Cutoff.standard 3).bound_pos hR 1 6).le

theorem pointwise (hv : ContDiff ℝ ∞ u) (hR : 0 < R)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : eLpNorm u 6 (volume.restrict (ball x R)) ≤ ENNReal.ofReal A)
    (hg : eLpNorm (classicalGradient u) 6 (volume.restrict (ball x R)) ≤ ENNReal.ofReal B) :
    ‖u x‖ ≤ ballConstant R * (A+B) := by
  have h₁ : MemLp u (ENNReal.ofReal 6) (volume.restrict (ball x R)) := by
    rw [ENNReal.ofReal_ofNat]
    exact ⟨hv.continuous.aestronglyMeasurable,hu.trans_lt ENNReal.ofReal_lt_top⟩
  have hd : ContDiff ℝ 1 u := hv.of_le (by simp)
  have h₂ : MemLp (classicalGradient u) (ENNReal.ofReal 6) (volume.restrict (ball x R)) := by
    rw [ENNReal.ofReal_ofNat]
    exact ⟨(classicalGradient_continuous hd).aestronglyMeasurable,hg.trans_lt ENNReal.ofReal_lt_top⟩
  have hw : HasWeakGradient (BallApprox.domain x R) u (classicalGradient u) :=
    ⟨hv.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ ↦
      hasWeakDeriv_of_contDiffOn hd.contDiffOn _⟩
  have hp : (↑(3 : ℕ) : ℝ) < 6 := by norm_num
  obtain ⟨_,v,_,_,_,_,_,hm,he,he'⟩ := Morrey.on_ball hp hR h₁ h₂ hw
  have hh := (hm.combined hp he).2
  rw [ENNReal.ofReal_ofNat] at hh
  have heq : u x = v x := he' u hv.continuous.continuousOn EventuallyEq.rfl (mem_ball_self hR)
  have hn := ballConstant_nonneg hR
  have hv₀ := Morrey.unitVolume_pos 3
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ballConstant R * (A+B)),
    ofReal_norm, heq]
  apply le_trans _ (hh.trans ?_)
  · exact le_iSup₂_of_le x (mem_ball_self hR) le_rfl
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hn,
      ENNReal.ofReal_add ha hb]
    exact mul_le_mul_right (add_le_add hu hg) _

def jetFactor (R : ℝ) (C : ℕ → ℝ) (n : ℕ) :=
  ballConstant R * (fieldConstant * C n + 3 * (fieldConstant * C (n+1)))

theorem jetFactor_nonneg (hR : 0 < R) (hC : ∀ i, 0 ≤ C i) (n : ℕ) :
    0 ≤ jetFactor R C n := by
  have := ballConstant_nonneg hR
  have := fieldConstant_nonneg
  have := hC n
  have := hC (n+1)
  unfold jetFactor
  positivity

theorem jet_bound (hv : ContDiff ℝ ∞ u) (hσ : UnitDirections σ)
    (hR : 0 < R) (hs : ball x R ⊆ H) (hC : ∀ i, 0 ≤ C i) (hE : 0 ≤ E)
    (h : Controls H n u (C n*E)) (h' : Controls H (n+1) u (C (n+1)*E)) :
    ‖jet σ u x‖ ≤ jetFactor R C n * E := by
  have hc : ContDiff ℝ ∞ (jet σ u) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ jet_contDiffAt hv.contDiffAt σ
  have := fieldConstant_nonneg
  have := hC n
  have := hC (n+1)
  exact (pointwise hc hR (by positivity) (by positivity)
    (local_six (h _ hσ) hs) (jet_gradient_bound hv hσ h' hs)).trans_eq (by unfold jetFactor; ring)

def derivativeFactor (R : ℝ) (C : ℕ → ℝ) (n : ℕ) :=
  (Fintype.card (Fin n → Fin 3) : ℝ) * jetFactor R C n

theorem derivative_bound (hv : ContDiff ℝ ∞ u) (hR : 0 < R) (hs : ball x R ⊆ H)
    (hC : ∀ i, 0 ≤ C i) (hE : 0 ≤ E)
    (h : Controls H n u (C n*E)) (h' : Controls H (n+1) u (C (n+1)*E)) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ derivativeFactor R C n * E := by
  apply (opNorm_le_sum_coords _).trans
  calc
    _ ≤ ∑ _ : Fin n → Fin 3, jetFactor R C n * E :=
      Finset.sum_le_sum fun τ _ ↦ jet_bound hv (σ := axis ∘ τ) (by intro i; simp)
        hR hs hC hE h h'
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]; rfl

theorem exists_derivative_factor (m : ℕ) (hR : 0 < R) (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {u : X → CorrectionValue} {E : ℝ}, ContDiff ℝ ∞ u → 0 ≤ E →
      (∀ i, i ≤ m+3 → Controls H i u (C i*E)) →
      ∀ n ≤ m+1, ∀ x : X, ball x R ⊆ H → ‖iteratedFDeriv ℝ n u x‖ ≤ B * E := by
  let D := derivativeFactor R C
  have hd (i) : 0 ≤ D i := mul_nonneg (Nat.cast_nonneg _) (jetFactor_nonneg hR hC i)
  refine ⟨1 + ∑ i ∈ Finset.range (m+2), D i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hd i), ?_⟩
  intro u E hv hE ht n hn x hx
  apply (derivative_bound hv hR hx hC hE (ht n (by omega)) (ht (n+1) (by omega))).trans
  apply mul_le_mul_of_nonneg_right _ hE
  exact (Finset.single_le_sum (f := D) (fun i _ ↦ hd i)
    (Finset.mem_range.mpr (by omega : n < m+2))).trans (le_add_of_nonneg_left zero_le_one)

end Curvature.Extension.Classical.Interior.Holder
