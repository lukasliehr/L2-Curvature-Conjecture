import Curvature.Coulomb.Window.PathProducts

/-!
# Derivatives of paths of classes

For `st:fd042-1:fixed-energy`. A subsequence of the difference quotients converges almost
everywhere, so the norm derivative of a path of classes is the pointwise derivative of its
representatives. A smooth function of a path in `C_b^r` is a path in `C_b^r`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Coulomb.Window

open Weighted (X)
open Connection
open Connection.Buffer (Cb H)

section Class

variable {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Y} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : Set ℝ} {t : ℝ}

/-- The norm derivative of a curve of classes is represented by the pointwise derivative. -/
theorem class_derivative (hu : UniqueDiffWithinAt ℝ J t) (ht : t ∈ J) {W : ℝ → Lp F p μ}
    {W' : Lp F p μ} (hd : HasDerivWithinAt W W' J t) {f : ℝ → Y → F} {f' : Y → F}
    (hW : ∀ s ∈ J, W s =ᵐ[μ] f s)
    (hf : ∀ᵐ x ∂μ, HasDerivWithinAt (fun s => f s x) (f' x) J t) : W' =ᵐ[μ] f' := by
  have hd₁ := hasDerivWithinAt_iff_tendsto_slope.mp hd
  haveI : (𝓝[J \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp
    (uniqueDiffWithinAt_iff_accPt.mp hu)
  obtain ⟨r,hr⟩ := exists_seq_tendsto (𝓝[J \ {t}] t)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hr).2
  have hr' := hr.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ,hφ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hd₁.comp hr')).exists_seq_tendsto_ae
  have hk : ∀ᵐ x ∂μ, ∀ k, (slope W t (r (k+N)) : Y → F) x =
      slope (fun s => f s x) t (r (k+N)) := by
    refine ae_all_iff.mpr fun k => ?_
    have hk := hN (k+N) (Nat.le_add_left _ _)
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (r (k+N) - t)⁻¹ (W (r (k+N)) - W t),
      Lp.coeFn_sub (W (r (k+N))) (W t),hW _ hk.1,hW t ht] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,slope_def_module]
  filter_upwards [hae,hk,hf] with x hx hk hf
  refine tendsto_nhds_unique hx ?_
  have hp := (hasDerivWithinAt_iff_tendsto_slope.mp hf).comp (hr'.comp hφ.tendsto_atTop)
  exact hp.congr fun k => (hk (φ k)).symm

end Class

/-- A smooth function of a path in `C_b^r`. -/
theorem BoundedPath.comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {a b : ℝ} {k : ℕ∞} {r : ℕ} {f : ℝ → X → V} (h : BoundedPath a b k r f) {P : V → W}
    (hP : ContDiff ℝ ∞ P) : BoundedPath a b k r fun t x => P (f t x) := by
  obtain ⟨F,hF,he⟩ := h
  refine ⟨Cb.substitute P ∘ F,Cb.substitute_path isOpen_univ hP.contDiffOn hF
    fun _ _ => subset_univ _,fun t ht => ?_⟩
  change Cb.field (Cb.substitute P (F t)) = _
  rw [Cb.substitute_field isOpen_univ hP.contDiffOn (subset_univ _),he t ht]
  rfl

end Curvature.Coulomb.Window
