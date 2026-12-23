import Curvature.Aggregation.SpectralSum.TensorAnnuli

/-!
# From the components to the localized operators

For Lemma `st:fd147-1:localized-pairing`, the last step. The length of `U_{p,0}h` is `|A_{a_p}h|`,
and the squared length of `U_{p,1}h` is the sum of the three squares `|A_{a_pg_t(N,E_k)}h|²` in the
given orthonormal frame. One bound for the four scalar multipliers and Borel inputs on
`1 ≤ |ξ| ≤ A` therefore bounds both operators for the classes of `L²(dξ)`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.PhaseSlab (size size_nonneg)
open Spectral hiding annulus
open SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)

/-- A common bound of the four scalar outputs gives the bound of `U_{m,r}` for `r ∈ {0,1}`. -/
theorem pairing_components {Cc : ℝ} (hC : 0 ≤ Cc) {m r : ℕ} (hr : r ≤ 1) {Λ : ℝ}
    (hc : ∀ (o : Option (Fin 3)) (g : Space → ℂ), Datum (band 1 Λ) g →
      eLpNorm (D.out (D.shellSymbol o m) g) 2 D.dV₀ ≤
        ENNReal.ofReal (Cc * D.e m) * eLpNorm g 2 volume)
    {h : Space → ℂ} (hh : MemLp h 2 volume)
    (h0 : ∀ᵐ ξ, ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Λ} → h ξ = 0) :
    eLpNorm (fun x => size D.datum.slab x (D.innerOp m r h x)) 2 D.dV₀ ≤
      ENNReal.ofReal (3 * Cc * D.e m) * eLpNorm h 2 volume := by
  obtain ⟨g,d,he⟩ := exists_band_datum (δ := 1) (A := Λ) (hh.toLp h) (by
    filter_upwards [hh.coeFn_toLp,h0] with ξ h1 h2 h3 using h1.trans (h2 h3))
  have h1 : h =ᵐ[volume] g := (he.trans hh.coeFn_toLp).symm
  have hg : Integrable g volume := d.integrable (band_support one_pos)
  have h2 : D.innerOp m r h = D.innerOp m r g := funext fun x => by
    rw [D.innerOp_eq,D.innerOp_eq,D.synth_congr h1]
  have hK : 0 ≤ Cc * D.e m := mul_nonneg hC (D.e_pos m).le
  rw [eLpNorm_congr_ae h1,h2]
  interval_cases r
  · refine (le_of_eq (eLpNorm_congr_norm_ae (D.flat_mem.mono fun x hx => ?_))).trans
      ((hc none g d).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl))
    rw [Real.norm_of_nonneg (size_nonneg _ _),D.inner_length_zero hx hg]
    exact congrArg norm (D.out_amplitude (w := D.aSymbol m) (fun θ => one_mul _) g).symm
  · let f : Fin 3 → ℝ × Space → ℂ := fun k => D.out (D.shellSymbol (some k) m) g
    have hf (k : Fin 3) : AEStronglyMeasurable (f k) D.dV₀ :=
      D.out_aesm one_pos (D.shellSymbol_smooth (some k) m) d
    have h3 : eLpNorm (fun x => size D.datum.slab x (D.innerOp m 1 g x)) 2 D.dV₀ ≤
        eLpNorm (∑ k, fun x => ‖f k x‖) 2 D.dV₀ := by
      refine eLpNorm_mono_ae (D.flat_mem.mono fun x hx => ?_)
      have h4 := D.inner_length_one hx hg D.frame m
      have h5 (k : Fin 3) : D.synth (fun x θ => ((D.aSymbol m x θ *
          D.datum.slab.slice x (D.N x θ) (D.frame.E k x) : ℝ) : ℂ)) g x = f k x :=
        D.out_amplitude (fun θ => mul_comm _ _) g
      simp only [h5] at h4
      have h6 : 0 ≤ ∑ k, ‖f k x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [Real.norm_of_nonneg (size_nonneg _ _),Finset.sum_apply,Real.norm_of_nonneg h6]
      refine le_of_sq_le_sq (h4.trans_le ?_) h6
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg _
    refine h3.trans ((eLpNorm_sum_le (fun k _ => (hf k).norm) one_le_two).trans ?_)
    refine (Finset.sum_le_sum fun k _ => (eLpNorm_norm (f k)).trans_le
      (hc (some k) g d)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      mul_assoc 3]

end PhysicalData

end Curvature.Aggregation
