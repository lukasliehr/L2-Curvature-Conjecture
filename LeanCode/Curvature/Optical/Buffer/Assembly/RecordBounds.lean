import Curvature.Optical.Buffer.Angular.GlobalSymbols

/-!
# The coefficients and measures of the angular record

Step 1 of `st:a19-angular-assembly:main`. The prepared buffer gives `|b-1| ≤ 128h ≤ 1/129`. The
amplitude is `c = -□_𝐠u`, so its bounds and the bounds of dc in the own-face norms hold for `-□_𝐠u`
and its differential. The lapse bounds `1/2 ≤ n ≤ 1` give `dV ≤ dt dμ_t ≤ 2dV`.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (amplitude face flatVolume flatVolume_compl lapseExt lapseExt_measurable slabVolume
  slabVolume_eq space)
open SlabCalculus (box)

private theorem one_le_double {r : ℝ} (hr : 1/2 ≤ r) : (1:ℝ≥0∞) ≤ 2 * ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `dV ≤ dt dμ_t ≤ 2dV` on the closed slab. -/
theorem BufferSlab.volume_comparison {S Λ : ℝ} (B : BufferSlab S Λ) :
    slabVolume B.slab ≤ flatVolume B.slab ∧
      flatVolume B.slab ≤ (2:ℝ≥0∞) • slabVolume B.slab := by
  have h0 : ∀ᵐ p ∂flatVolume B.slab, lapseExt B.slab p ≤ 1 ∧ 1 ≤ 2 * lapseExt B.slab p := by
    refine mem_of_superset (compl_mem_ae_iff.mpr (flatVolume_compl B.slab)) fun p hp => ?_
    have h1 : p ∈ space (Time.Domain.closedInterval B.pos) Space := not_not.mp hp
    have h2 := B.lapse p.1 h1.1 p.2
    change ENNReal.ofReal (indicator _ _ p) ≤ 1 ∧ 1 ≤ 2 * ENNReal.ofReal (indicator _ _ p)
    rw [indicator_of_mem h1]
    exact ⟨ENNReal.ofReal_le_one.mpr h2.2,one_le_double h2.1⟩
  rw [slabVolume_eq]
  refine ⟨(withDensity_mono (h0.mono fun p h => h.1)).trans_eq withDensity_one,?_⟩
  rw [← withDensity_smul _ (lapseExt_measurable B.slab)]
  exact withDensity_one.symm.trans_le (withDensity_mono (h0.mono fun p h => h.2))

namespace AngularCap

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀} {F : CapChoices}
    {S h η I₀ cs : ℝ} {j : ℕ} (D : AngularCap P F S h η I₀ cs j)

/-- The own-face norm depends on the values on the slab. -/
theorem ownNorm_congr {F G : ℝ × Space → ℝ≥0∞} (θ : Sphere)
    (he : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → F q = G q) : D.ownNorm 2 θ F = D.ownNorm 2 θ G := by
  refine iSup_congr fun v => eLpNorm_congr_ae ?_
  filter_upwards [BufferSlab.face_slab (B := D.toBufferSlab) v θ] with q hq using he q hq.1

/-- `|b-1| ≤ 1/128` and `c = -□_𝐠u` at every point of the closed slab. -/
theorem coefficients (hh : h ≤ 1/(128*129)) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    |D.b p θ - 1| ≤ 1/128 ∧ amplitude D.phase p θ = -box D.slab (D.phase.phase θ) p := by
  refine ⟨?_,by rw [box_phase D.phase θ hp,neg_neg]⟩
  have h1 := D.normalized.close p.1 hp p.2 θ
  have h2 := D.toBufferSlab.gramDefect_nonneg p θ
  have h3 := norm_nonneg (D.db p θ)
  have h4 : 128*h ≤ 1/128 := by linarith
  linarith

variable {D} in
/-- The bounds of c and dc hold for the wave operator of the phase and its differential, in the same
own-face norms. -/
theorem SymbolEstimates.wave_total {C : ℝ} {Ca : ℝ → ℝ} (H : D.SymbolEstimates C Ca) :
    (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ, ‖-box D.slab (D.phase.phase θ) p‖ₑ) +
      (⨆ θ, (D.ownNorm 2 θ (fun q => ‖-box D.slab (D.phase.phase θ) q‖ₑ) +
        D.ownNorm 2 θ (fun q => ‖PhaseSlab.size D.slab q (one
          (diff (Time.Domain.closedInterval D.pos)
            (fun q => -box D.slab (D.phase.phase θ) q) q))‖ₑ))) ≤ ENNReal.ofReal (C*η) := by
  have h1 (θ : Sphere) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
      -box D.slab (D.phase.phase θ) q = amplitude D.phase q θ := by
    rw [box_phase D.phase θ hq,neg_neg]
  have h2 (θ : Sphere) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
      diff (Time.Domain.closedInterval D.pos) (fun q => -box D.slab (D.phase.phase θ) q) q =
        D.dAmplitude q θ :=
    diff_same (J := Time.Domain.closedInterval D.pos) (E := Space) (fun q hq => h1 θ hq) hq
  refine le_trans (le_of_eq ?_) H.amplitude_total
  refine congrArg₂ (· + ·) (iSup_congr fun p => iSup_congr fun hp => iSup_congr fun θ =>
    congrArg enorm (h1 θ hp.1)) (iSup_congr fun θ => congrArg₂ (· + ·)
      (D.ownNorm_congr θ fun q hq => congrArg enorm (h1 θ hq))
        (D.ownNorm_congr θ fun q hq => ?_))
  rw [h2 θ hq]

end AngularCap
end Curvature.Optical.Buffer
