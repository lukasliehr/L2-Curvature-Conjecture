import Curvature.Aggregation.AngularProducts.Field
import Curvature.Optical.Buffer.CapFamilies

/-!
# The weighted cap without a separated partner

Lemma `st:a25-tangential:physical-caps`. The transport record of one centre bounds its cap with the
radial exponent zero, the power `b⁻¹` and no increment slots by `C₀ e γ_ν` in `L²(dV)`. At a point
of the slab the amplitude `b⁻¹f` is bounded in the angle, so Fubini's theorem identifies this cap
with the cap field `V_ν` of the prefix. The mass is the one of `h₀`. No second centre occurs.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (Point.amplitude Point.cap_eq Point.absolute)
open Optical.NormalData (Event)
open Optical.PhaseSlab (space)
open TransportCap (power power_apply rank)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}

namespace CapTransfer

/-- An array without indices has the length of its only entry. -/
theorem norm_scalar (x : PiLp 2 fun _ : Fin 0 → Fin 3 => ℂ) (i : Fin 0 → Fin 3) :
    ‖x i‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)]
  exact congrArg (fun i => ‖x i‖) (Subsingleton.elim _ _)

end CapTransfer

/-- The amplitude `b⁻¹f` is bounded in the angle at every point of the closed slab. -/
theorem SignedPrefix.amplitude_bounded (X : SignedPrefix C S η) (r : ℕ) {q : Event}
    (hq : q.1 ∈ Icc 0 S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, ‖(X.amplitude r q θ : ℂ)‖ ≤ M := by
  have hc : ContinuousOn (fun θ : Sphere => (X.amplitude r q θ : ℂ)) univ :=
    Complex.continuous_ofReal.comp_continuousOn ((X.amplitude_continuousOn r).comp
      (by fun_prop : Continuous fun θ : Sphere => (q,θ)).continuousOn
        fun θ _ => ⟨⟨hq,mem_univ _⟩,mem_univ _⟩)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc
  exact ⟨|M|,abs_nonneg M,fun θ => (hM θ (mem_univ θ)).trans (le_abs_self M)⟩

/-- At a point of the closed slab the cap field `V_ν` is the only entry of the cap of the transport
record with the symbol `b⁻¹f`, the radial exponent zero and no increment slots. -/
theorem CapChoice.field_cap (s : CapChoice X) {K : ℝ} (hK : X.ComparedAt K) (hs : s.Chord K)
    {Ksh : ℝ} (h₁ : 1 ≤ Ksh) (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) {q : Event}
    (hq : q.1 ∈ Icc 0 S) :
    ‖X.V s.j s.r s.h s.ν q‖ = ‖(s.transportCap hK hs).signed X.frame 0 0 (fun q θ =>
      (X.transportAt hK).b q θ ^ (-1:ℤ) *
        (X.transportAt hK).symbol (X.localizerAt h₁ hχ) s.r q θ) q‖ := by
  let o := (s.transportCap hK hs).capData.operator X.frame
  let H : Event → Sphere → ℂ := fun q θ => (X.amplitude s.r q θ : ℂ)
  have hF : (s.transportCap hK hs).signed X.frame 0 0 (fun q θ =>
      (X.transportAt hK).b q θ ^ (-1:ℤ) *
        (X.transportAt hK).symbol (X.localizerAt h₁ hχ) s.r q θ) q = o.signed 0 0 H q := by
    have h : (fun (q : Event) (θ : Sphere) => (((X.transportAt hK).b q θ ^ (-1:ℤ) *
        (X.transportAt hK).symbol (X.localizerAt h₁ hχ) s.r q θ : ℝ) : ℂ)) = H := by
      funext q θ
      rw [zpow_neg_one]
      rfl
    exact congrArg (fun F : Event → Sphere → ℂ => o.signed 0 0 F q) h
  have hB : o.Borel H := by
    have h1 : ContinuousOn (Function.uncurry H) (space X.time Space ×ˢ o.cap) :=
      (Complex.continuous_ofReal.comp_continuousOn (X.amplitude_continuousOn s.r)).mono
        (prod_mono subset_rfl (subset_univ _))
    exact (continuousOn_iff_continuous_restrict.mp h1).measurable
  obtain ⟨M,h0,hM⟩ := X.amplitude_bounded s.r hq
  have ha : (0:ℤ) ∈ Icc (-2:ℤ) 1 := ⟨by norm_num,by norm_num⟩
  have h1 := (Point.cap_eq o (k := 0) ⟨hq,mem_univ _⟩ ha hB (fun θ _ => hM θ) h0).1
  have h2 := (Point.absolute o (k := 0) ⟨hq,mem_univ _⟩ ha hB (fun θ _ => hM θ) h0).1
  let L : (PiLp 2 fun _ : Fin 0 → Fin 3 => ℂ) →L[ℂ] ℂ :=
    PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 0 → Fin 3 => ℂ) default
  have h3 := Spectral.synthesis_map L h2
  have h4 : (fun θ => L (Point.amplitude o 0 H q θ)) =
      fun θ => ((X.system s.j).η s.ν θ : ℂ) • H q θ := by
    funext θ
    change ((X.system s.j).η s.ν θ : ℂ) • power 0 (o.w q θ) (H q θ) default = _
    rw [power_apply,Finset.univ_eq_empty,Finset.prod_empty,Complex.ofReal_one,one_smul]
  have h5 : o.h 0 = s.h := by
    funext ξ
    refine (s.radial 0 ξ).1.trans ?_
    rw [zpow_zero,Complex.ofReal_one,one_mul]
  have h6 : X.V s.j s.r s.h s.ν q = L (o.signed 0 0 H q) := by
    rw [h1,h3,h4,h5]
    exact Spectral.synthesis_angular_weight _ _ _ _
  rw [hF,h6]
  exact CapTransfer.norm_scalar _ _

/-- The bound of the cap field with the constant `C₀` of the transport record. -/
theorem ProductField.cap_field {κ : ProductConstants} {Xo Yo : Event → Sphere → Tensor Space 0 2}
    {lo hi : ℝ} (h : ProductField κ X Xo Yo lo hi) (s : CapChoice X) :
    eLpNorm (X.V s.j s.r s.h s.ν) 2 X.dV ≤
      ENNReal.ofReal (κ.C₀ * X.e s.r * (X.system s.j).γ s.h s.ν) := by
  have h1 := (h.caps s).transport.rays.bulk X.frame 0 ⟨by norm_num,by norm_num⟩ 0 s.r (-1)
    ⟨by norm_num,by norm_num⟩
  have h2 : rank κ.A₀ κ.C₀ (s.transportCap h.compared (h.caps s).chord_transport).c 0 = κ.C₀ := by
    rw [rank,pow_zero,Nat.cast_zero,add_zero,one_pow,mul_one,mul_one]
  have h3 : (s.transportCap h.compared (h.caps s).chord_transport).γ =
      (X.system s.j).γ s.h s.ν := s.weighted_spec.2.2.1
  rw [h2,h3] at h1
  refine (eLpNorm_congr_norm_ae ?_).trans_le h1
  have h4 : ∀ᵐ q ∂X.dV, q.1 ∈ Icc 0 S := Optical.PhaseSlab.slabVolume_carrier _
  filter_upwards [h4] with q hq
  exact s.field_cap h.compared (h.caps s).chord_transport κ.one_le_Ksh h.cutoff hq

/-- **Lemma** `st:a25-tangential:physical-caps`. The constant depends only on the numerical choices.
It serves every signed prefix with the field (4), on either increasing branch, every power `p`,
scale `Λ = 2^j`, cell `Ω`, datum `h₀` supported in the cell and every centre `ν` of `Γ(Ω)`. A
partner of the centre is not needed. -/
theorem physical_caps (κ : ProductConstants) : ∃ Ccap : ℝ, 1 ≤ Ccap ∧
    ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
      {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
      {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ}, ProductField κ X Xo Yo lo hi →
      ∀ s : CapChoice X, eLpNorm (X.V s.j s.r s.h s.ν) 2 X.dV ≤
        ENNReal.ofReal (Ccap * (η * (1/64) ^ s.r) * (X.system s.j).γ s.h s.ν) :=
  ⟨κ.C₀,κ.one_le_C₀,fun h s => h.cap_field s⟩

end Curvature.Aggregation
