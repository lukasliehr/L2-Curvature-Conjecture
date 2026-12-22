import Curvature.Exterior.GraphJets.InteriorStep
import Curvature.Exterior.GraphJets.Differentiated.Words

/-!
# The first graph estimate and the differentiated interior problems

For `st:fd094-1:graph-jets`, start at exponent twelve before
estimating the differentiated right sides. Once a word source is
controlled in L⁶, the same principal matrix gives a Hölder estimate
and the two additional derivatives on the next ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O μ J)
open Extension.Ball.Density (D₂)
open Extension.Classical (holderNorm)
open Optical.JetProducts (jet)

theorem start (K D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η τ M H t : ℝ} {f : Fields}
      {j : ℕ} {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space}
      {d : Comparison p η f j c τ M C}, Buffered d H Y → t ∈ Icc 0 (width f j) →
      H ≤ K → (∀ z ∈ O (3/8), |forcing d Y t z| ≤ D * f.enlarged η j) →
      Base (u d Y t) (f.enlarged η j) B := by
  obtain ⟨E,hE,he⟩ := apply_interior 0 (Or.inr rfl) K (8*D)
  refine ⟨3*E,by linarith,?_⟩
  intro p η τ M H t f j c C Y d h ht hk hF
  have hb := (sizes h).1.trans (sizes h).2.1
  have hu := u_smooth h ht
  have hh (z) (hz : z ∈ O (3/8)) : ‖u d Y t z‖ ≤ K * f.enlarged η j :=
    (Real.norm_eq_abs _).trans_le ((h.height t ht z hz).trans (mul_le_mul_of_nonneg_right hk hb))
  obtain ⟨hm,hj⟩ := bounded (by norm_num : (3:ℝ)/8 ∈ Ioc (0:ℝ) 1) (Or.inr rfl)
    (forcing_smooth h ht).continuousOn (fun z hz => (Real.norm_eq_abs _).trans_le (hF z hz))
  have hJ : J (A d Y t) 0 (u d Y t) =ᵐ[μ (3/8)] forcing d Y t :=
    (ae_restrict_mem (show MeasurableSet (O (3/8)) from measurableSet_ball)).mono
      fun _ hz => equation h ht hz
  simp only [radius_zero] at he
  rw [← mul_assoc] at hj
  obtain ⟨hs,hc⟩ := he hb (a := A d Y t) (fun _ hz => A_close h ht hz) hu hh (hm.ae_eq hJ.symm)
    ((congrArg ENNReal.toReal (eLpNorm_congr_ae hJ)).trans_le hj)
  rw [ENNReal.ofReal_ofNat] at hs
  have hpos := mul_nonneg (zero_le_one.trans hE) hb
  refine ⟨fun z hz => ?_,?_,?_⟩
  · have hy := jet_of_holder (hu.mono (outer_subset 1)) hpos hc hz
    rwa [pow_one,← mul_assoc] at hy
  · have hx := (Interior.plateau (radius_pos 1) (radius_succ_lt 0)
      (by rw [radius_zero]; exact hu) 12).2.1
    rwa [ENNReal.ofReal_ofNat] at hx
  · exact (ENNReal.toReal_le_of_le_ofReal hpos hs).trans
      (mul_le_mul_of_nonneg_right (by linarith : E ≤ 3*E) hb)

theorem word_step (q : ℕ) (K D : ℝ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {b : ℝ}, 0 ≤ b → ∀ {v : Space → ℝ} {a : Space → Einstein.Mat 3},
      ContDiffOn ℝ ∞ v (O (radius q)) →
      (∀ z ∈ O (radius q), ‖a z - 1‖ ≤ graphThreshold) →
      (∀ z ∈ O (radius q), jet q v z ≤ K*b) →
      (∀ σ : Fin q → Fin 3, MemLp (J a 0 (word σ v)) 6 (μ (radius q)) ∧
        (eLpNorm (J a 0 (word σ v)) 6 (μ (radius q))).toReal ≤ D*b) →
      ∀ σ : Fin q → Fin 3, eLpNorm (D₂ (word σ v)) 6 (μ (radius (q+1))) ≤
        ENNReal.ofReal (E*b) ∧ holderNorm (O (radius (q+1))) 1 (1/2) (word σ v) ≤
          ENNReal.ofReal (E*b) := by
  obtain ⟨E,hE,h⟩ := apply_interior q (Or.inl rfl) K D
  norm_num only [ENNReal.ofReal_ofNat,show (1-3/6:ℝ) = 1/2 by norm_num] at h
  refine ⟨E,hE,?_⟩
  intro b hb v a hv ha hk hs σ
  refine h hb ha (word_smooth isOpen_ball hv σ) (fun z hz => ?_) (hs σ).1 (hs σ).2
  exact (word_bound isOpen_ball hv hz σ).trans ((Optical.JetProducts.term le_rfl).trans (hk z hz))

end Curvature.Exterior.GraphJets
