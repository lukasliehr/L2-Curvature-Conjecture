import Curvature.Initial.PacketSobolev.Axis

/-!
# H¹ bounds for each first derivative

In `st:scalar-assembly:selected-packet:words`, use the same spatial
representative in the trace and the volume. Interpolate the second
and sixth norms of each first derivative. The first weak derivative
agrees with the given smooth derivative before taking operator norms.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketSobolev
open Angular (Sphere Space)
open PacketInput (Parameters Input H2real)
open DiagonalCaps (Geometry H1real)
open Sobolev (L2Class Hs axis)

open Selected.Background (exponent real_h1_p)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Space → E}

theorem one (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ u : Hs.realSpace 1 3 E, ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f := by
  have hh (s : ℝ) (hp : 0 ≤ s) (h : s = ((1 : ℕ) : ℝ)) :
      ∃ u : Hs.realSpace s 3 E, ⇑(Hs.realPhysical hp u) =ᵐ[volume] f := by
    subst s
    exact realize hs hc 1
  exact hh 1 zero_le_one Nat.cast_one.symm

theorem two (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ u : Hs.realSpace 2 3 E, ⇑(Hs.realPhysical (by norm_num) u) =ᵐ[volume] f := by
  simpa only [Nat.cast_ofNat] using realize hs hc 2

theorem part_one (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : Fin 3) :
    H1real (part f j) ≤ H2real f := by
  obtain ⟨u,he⟩ := two hs hc
  obtain ⟨v,hv,hb⟩ := partial_class zero_le_one (by norm_num) hs u he j
  rw [h1_eq v hv,h2_eq u he]
  exact hb

theorem derivative_two (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm (fderiv ℝ f) 2 volume ≤ 3 * H1real f := by
  obtain ⟨u,he⟩ := one hs hc
  rw [h1_eq u he]
  refine axes (by norm_num) _ (part f) (fun j => (part_smooth hs j).continuous.aestronglyMeasurable)
    (fun x => norm_le _) (fun j => ?_)
  obtain ⟨w,hw,hb⟩ := partial_class le_rfl (by norm_num) hs u he j
  exact (physical_le w hw).trans hb

theorem one_two (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm f 2 volume ≤ H1real f := by
  obtain ⟨u,he⟩ := one hs hc
  rw [h1_eq u he]
  exact physical_le u he

def interpolation := ENNReal.ofReal Sobolev.S₃ ^ exponent 4

theorem interpolation_lt : interpolation < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (Selected.Background.exponent_spec
    (by norm_num : (4:ℝ) ∈ Icc (2:ℝ) 6)).1.1 ENNReal.ofReal_ne_top

theorem one_four (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm f 4 volume ≤ interpolation * H1real f := by
  obtain ⟨u,he⟩ := one hs hc
  rw [h1_eq u he,← eLpNorm_congr_ae he]
  simpa only [ENNReal.ofReal_ofNat,interpolation] using! real_h1_p (by norm_num : (4:ℝ) ∈ Icc (2:ℝ) 6) u

theorem two_point (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Space) :
    ‖f x‖ₑ ≤ Sobolev.embeddingConstant 3 2 * H2real f := by
  obtain ⟨u,he⟩ := two hs hc
  rw [h2_eq u he]
  apply CapTests.pointwise hs.continuous.enorm _ x
  have hh := Selected.Background.real_h2_sup u
  rw [eLpNorm_congr_ae he,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm] at hh
  exact (ENNReal.ae_le_essSup _).mono fun _ h => h.trans hh

end Curvature.Initial.PacketSobolev
