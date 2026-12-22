import Curvature.Initial.LeafAmplitude
import Curvature.Initial.Differentiate
import Curvature.Fourier.Normalization.Gradient

/-!
# The scalar amplitude derivative

For `st:fd085-1:word-derivatives`, keep the physical H¹ membership
and the weak gradient of the original representative together.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Manifold
noncomputable section

namespace Curvature.Initial.WordDerivatives
open Angular (Sphere Space)
open ScalarAssembly
open Inversion (Seed Sign p)
open Parabolic.Graph (Field)
open Bounds (D Bounded)
open Sobolev (L2Class Gradient HasWeakGradient HasWeakDeriv Hs axis)
open ScalarSigns (timesRadius timesRadius_ae)
open Differentiate (leading partialX rate)

structure Bound (F : Space → ℂ) (C : ℝ) : Prop where
  mem : MemLp F 2 volume
  one : mem.toLp F ∈ Set.range (Hs.physical zero_le_one)
  gradient : ∃ G : L2Class 3 (Gradient 3 ℂ), HasWeakGradient ⊤ F G ∧ ‖G‖ ≤ C

theorem of_components {F : Space → ℂ} {d : Fin 3 → Space → ℂ} (h : MemLp F 2 volume)
    (hd : ∀ j, HasWeakDeriv volume ⊤ [axis j] F (d j))
    (hm : ∀ j, MemLp (d j) 2 volume) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ j, lpNorm (d j) 2 volume ≤ C) : Bound F (√3 * C) := by
  let G : Space → Gradient 3 ℂ := fun x => WithLp.toLp 2 fun j => d j x
  have hg : MemLp G 2 volume := memLp_piLp_iff.mpr hm
  refine ⟨h,?_,hg.toLp G,⟨(h.locallyIntegrable (by norm_num)).locallyIntegrableOn _,?_⟩,?_⟩
  · rw [← Fourier.Normalization.radial_iff_one,Fourier.Normalization.radial_iff_partials]
    exact fun j => ⟨(hm j).toLp _,(hd j).congr (ae_restrict_of_ae h.coeFn_toLp.symm)
      (ae_restrict_of_ae (hm j).coeFn_toLp.symm)⟩
  · intro j
    refine (hd j).congr EventuallyEq.rfl (ae_restrict_of_ae ?_)
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Lp.norm_toLp,Sobolev.eLpNorm_gradient_sq hg,mul_pow,Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ ∑ _j : Fin 3, (C : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro j _
      change (eLpNorm (d j) 2 volume).toReal ^ 2 ≤ _
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        ((toReal_eLpNorm (hm j).1).trans_le (hb j)) _
    _ = _ := by simp

theorem Bound.class_gradient {F : Space → ℂ} {C : ℝ} (h : Bound F C) :
    ∃ G : L2Class 3 (Gradient 3 ℂ), HasWeakGradient ⊤ (h.mem.toLp F) G ∧ ‖G‖ ≤ C := by
  obtain ⟨G,hG,hb⟩ := h.gradient
  exact ⟨G,⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    fun j => (hG.2 j).congr (ae_restrict_of_ae h.mem.coeFn_toLp.symm) EventuallyEq.rfl⟩,hb⟩

theorem Bound.frequency {F : Space → ℂ} {C : ℝ} (h : Bound F C) :
    h.mem.toLp F ∈ Bounds.absoluteDomain ∧ ‖Bounds.absolute ⟨h.mem.toLp F,
      (Fourier.Normalization.radial_iff_one _).mpr h.one⟩‖ ≤ C := by
  obtain ⟨G,hG,hb⟩ := h.class_gradient
  have hr := (Fourier.Normalization.radial_iff_one _).mpr h.one
  refine ⟨hr,?_⟩
  rw [Fourier.Normalization.gradient_norm hG] at hb
  change ‖FIO.frequency.symm (hr.toLp _)‖ ≤ C
  rw [LinearIsometryEquiv.norm_map]
  exact ((Lp.norm_toLp _ hr).trans (toReal_eLpNorm hr.1)).trans_le hb

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {b : Space × Sphere → ℂ} (hb : Bounded b) (h : D)

theorem T_eq : a.T σ hb h = Differentiate.T (p u σ) b h.val :=
  Bounds.scalar _ _ _

theorem rate_eq (j : Fin 3) (hq : Bounded (leading (p u σ) b j)) (hd : Bounded (partialX j b)) :
    rate (p u σ) b h.val j =
      Complex.I • a.T σ hq (timesRadius h) + a.T σ hd h := by
  rw [T_eq,T_eq]
  have hv : ⇑(timesRadius h).val =ᵐ[volume] Differentiate.radial h.val := by
    refine (timesRadius_ae h).trans (.of_forall fun ξ => ?_)
    rw [Bounds.radial,Differentiate.radial,Complex.real_smul]
  rw [Differentiate.congr _ _ hv]
  rfl

theorem rate_weak (hs : ContMDiff M 𝓘(ℝ,ℂ) ∞ b) (j : Fin 3) :
    HasWeakDeriv volume ⊤ [axis j] (a.T σ hb h) (rate (p u σ) b h.val j) := by
  obtain ⟨_,_,hR⟩ := h.property
  rw [T_eq]
  exact Differentiate.weak (a.signed σ).smooth hs (Lp.memLp h.val) hR j ⊤

end Curvature.Initial.WordDerivatives
