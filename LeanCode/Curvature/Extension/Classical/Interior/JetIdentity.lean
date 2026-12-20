import Curvature.Extension.Classical.Interior.LocalizedMap

/-!
# Translating the local constraint equation

The translated residual equals the translated source as an L² class on
the smaller shell. Compactness gives a single neighbourhood of parameter
zero for this equality. Differentiating there recovers the classical
source derivatives in L², including their norms.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Radial.Translate Residual
attribute [local instance] correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

variable {m : ℕ} {S : Set X}

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E}

theorem jet_smooth (hf : ContDiff ℝ ∞ f) (σ : Fin m → X) : ContDiff ℝ ∞ (jet σ f) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ => X) E σ).contDiff.comp
    (hf.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + m ≤ ⊤)))

theorem jet_compact (hk : HasCompactSupport f) (σ : Fin m → X) : HasCompactSupport (jet σ f) :=
  (hk.iteratedFDeriv (𝕜 := ℝ) m).comp_left
    (map_zero (ContinuousMultilinearMap.apply ℝ (fun _ => X) E σ))

theorem jet_congr (he : f =ᶠ[𝓝ˢ S] g) (σ : Fin m → X) : jet σ f =ᶠ[𝓝ˢ S] jet σ g := by
  filter_upwards [he.eventually_nhdsSet] with x hx
  exact congrArg (fun D : X [×m]→L[ℝ] E => D σ)
    (EventuallyEq.iteratedFDeriv ℝ (show f =ᶠ[𝓝 x] g from hx) m).eq_of_nhds

end Jets

theorem translate_local {E : Type*} {f g : X → E} (hk : IsCompact S)
    (h : f =ᶠ[𝓝ˢ S] g) :
    ∀ᶠ a in 𝓝 (0 : X), EqOn (translate a f) (translate a g) S := by
  obtain ⟨r, hr, h'⟩ := (hasBasis_nhdsSet_thickening hk).eventually_iff.mp h
  filter_upwards [ball_mem_nhds (0:X) hr] with a ha
  intro x hx
  exact h' (mem_thickening_iff.mpr ⟨x,hx,by simpa [mem_ball,dist_eq_norm] using ha⟩)

variable {v w : X → CorrectionValue} {z : Correction} {u : X → SourceValue}

theorem nonlinear_local (he : w =ᶠ[𝓝ˢ S] v) :
    nonlinear w =ᶠ[𝓝ˢ S] nonlinear v := by
  filter_upwards [he.eventually_nhdsSet] with x hx using nonlinear_congr hx

theorem jet_source (hk : IsCompact S) (hS : S ⊆ closure (shellD : Set X))
    (hz : ‖z‖ < τ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hr : Represents z w)
    (hu : ContDiff ℝ ∞ u) (he : u =ᶠ[𝓝ˢ S] nonlinear w) (σ : Fin m → X) :
    lpNorm (jet σ u) 2 (volume.restrict S) =
      ‖readSource S (jet σ (N ∘ (fun h => translateCorrection h z)) 0)‖ := by
  let μ := volume.restrict S
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  let L : (X →ᵇ SourceValue) →L[ℝ] Lp SourceValue 2 μ :=
    BoundedContinuousFunction.toLp 2 μ ℝ
  let g := κ.toFun • u
  have hg : ContDiff ℝ ∞ g := κ.smooth.smul hu
  have hb : Calculus.BoundedJets g univ := compact_jets hg κ.compact.smul_right
  have he' : g =ᶠ[𝓝ˢ S] u := by
    filter_upwards [κ.plateau.filter_mono (nhdsSet_mono hS)] with x hx
    simp [g,hx]
  let Z := fun h => translateCorrection h z
  have hZ : ContDiffAt ℝ ∞ Z 0 := smooth_shift_correction hw hc hr
  have h₀ : Z 0 = z := hr.shift_zero
  have hN : ContDiffAt ℝ ∞ (N ∘ Z) 0 :=
    (N_smooth_at (z := Z 0) (by rwa [h₀])).comp _ hZ
  have hsmall : ∀ᶠ a in 𝓝 (0 : X), ‖Z a‖ < τ :=
    hZ.continuousAt.norm.eventually (gt_mem_nhds (by change ‖Z 0‖ < τ; rwa [h₀]))
  have hF : readSource S ∘ (N ∘ Z) =ᶠ[𝓝 (0:X)] L ∘ shift hg hb := by
    filter_upwards [hsmall, translate_local hk (he'.trans he)] with a ha ha'
    have hw' : ContDiff ℝ ∞ (translate a w) := hw.comp (contDiff_id.add contDiff_const)
    have hrep := field_ae (local_N ha hw' (hr.translated a))
    rw [nonlinear_translate] at hrep
    apply Lp.ext
    refine (readSource_ae S _).trans (EventuallyEq.trans ?_
      (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (shift hg hb a)).symm)
    filter_upwards [ae_restrict_of_ae hrep,ae_restrict_mem hk.measurableSet] with x hx hx'
    exact hx.trans (ha' hx').symm
  have heq : readSource S (jet σ (N ∘ Z) 0) = L (jet σ (shift hg hb) 0) := by
    rw [← jet_comp hN, ← jet_comp (shift_smooth hg hb).contDiffAt]
    exact congrArg (fun D : X [×m]→L[ℝ] Lp SourceValue 2 μ => D σ)
      (hF.iteratedFDeriv ℝ m).eq_of_nhds
  have heq' : ⇑(L (jet σ (shift hg hb) 0)) =ᵐ[μ] jet σ u := by
    refine (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ _).trans ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    change (iteratedFDeriv ℝ m (shift hg hb) 0 σ) x = _
    rw [shift_iterated,add_zero]
    exact ((jet_congr he' σ).filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  change _ = ‖readSource S (jet σ (N ∘ Z) 0)‖
  rw [heq,Lp.norm_def,eLpNorm_congr_ae heq',
    toReal_eLpNorm (jet_smooth hu σ).continuous.aestronglyMeasurable]

end Curvature.Extension.Classical.Interior
