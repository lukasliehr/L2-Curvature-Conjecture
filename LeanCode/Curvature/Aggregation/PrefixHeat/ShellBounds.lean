import Curvature.Aggregation.PrefixHeat.ExteriorLink
import Curvature.Optical.Buffer.ExteriorCoefficients

/-!
# The records of field (3) on the exterior shells

Step 1 of `st:fd147-3:exterior`. The sequence of the exterior records is extended by zero to the
dyadic numbers below `R_ext`. Every shell which meets `|x| > R₀` has index at least that of `R_ext`,
so the estimates at the size `η` hold on all of these shells, with the same `ℓ²` bound.
-/

open Set Manifold
open scoped ContDiff ENNReal Manifold Matrix.Norms.Frobenius RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Exterior (enlargedEnvelope radius)
open Exterior.RoundJets (length mixed)
open Initial.Annulus (Parameters)
open Initial.CapArea (Frame)
open Mixed (derivs derivs_axis)
open NormalRecord (Multipliers)
open Optical.Buffer (scaled_term)
open Optical.Lapse.FixedExterior (Envelope outside shell shell_radius)
open Optical.NormalData (minus)
open Sobolev (MultiIndex axis)
open Weighted (degree)

namespace PrefixHeat

/-- A sequence on the dyadic numbers `2^j ≥ 2^J`, extended by zero. -/
def dyadicExtend (J : ℕ) (a : ℕ → ℝ) (j : ℤ) : ℝ := if (J : ℤ) ≤ j then a j.toNat else 0

theorem dyadicExtend_nat {J n : ℕ} (a : ℕ → ℝ) (h : J ≤ n) : dyadicExtend J a (n : ℤ) = a n := by
  rw [dyadicExtend,if_pos (by exact_mod_cast h),Int.toNat_natCast]

/-- The extension by zero does not increase the square sum. -/
theorem dyadicExtend_envelope (R₀ : ℝ) {A : ℝ} (J : ℕ) {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (h : ∀ F : Finset ℕ, ∑ j ∈ F, a j ^ 2 ≤ A ^ 2) : Envelope R₀ A (dyadicExtend J a) where
  nonneg j _ := by
    rw [dyadicExtend]
    split_ifs
    · exact h0 _
    · exact le_rfl
  square F _ := by
    have h1 : ∑ j ∈ F, dyadicExtend J a j ^ 2 =
        ∑ j ∈ F.filter fun j => (J : ℤ) ≤ j, a j.toNat ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dyadicExtend]
      split_ifs
      · rfl
      · exact zero_pow two_ne_zero
    have h2 : Set.InjOn Int.toNat (F.filter fun j => (J : ℤ) ≤ j : Finset ℤ) := by
      intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      omega
    rw [h1,← Finset.sum_image (f := fun n => a n ^ 2) h2]
    exact h _

/-- A shell which meets `|x| > R₀ ≥ 2^J` has index at least `J`. -/
theorem shell_index {R₀ : ℝ} {J : ℕ} (hJ : radius J ≤ R₀) {x : Space} (hx : x ∈ outside R₀) {j : ℤ}
    (hj : x ∈ shell j) : ∃ n : ℕ, J ≤ n ∧ j = n := by
  have h1 : (2:ℝ)^(J:ℤ) < 2^(j+1) := by
    rw [zpow_natCast,zpow_add_one₀ (by norm_num),mul_comm]
    exact hJ.trans_lt (lt_trans hx hj.2)
  have h2 : (J:ℤ) ≤ j := Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ one_lt_two).mp h1)
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg J).trans h2)
  exact ⟨n,by exact_mod_cast h2,rfl⟩

end PrefixHeat

namespace PrefixData.Base

open PrefixHeat (dyadicExtend dyadicExtend_nat dyadicExtend_envelope shell_index)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- The bounds of the exterior records at one point of a shell `D ≤ |x| < 2D` with `D = 2^j`, for
the fields `d` of the product and the value `E` of the sequence. -/
structure ShellBounds {Λ Rc S : ℝ} (d : Exterior.ScaledPhase Λ 1 Rc S) (C₆ B : ℝ) (t : ℝ) (j : ℤ)
    (E : ℝ) (x : Space) : Prop where
  nonneg : 0 ≤ E
  one_le : 1 ≤ (2:ℝ)^j
  phase : ∀ (θ : Sphere) (b : Frame θ) (γ : MultiIndex 3) (k : ℕ), ∑ i, γ i + k ≤ 6 →
    (length b (mixed (Exterior.Phase.rho d t) γ k x θ) ≤
        C₆ * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E ∧
      length b (mixed (Exterior.Phase.lapse d t) γ k x θ) ≤
        C₆ * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E) ∧
    length b (mixed (Exterior.Phase.momentum d t) γ k x θ) ≤
      C₆ * ((2:ℝ)^j)^(-(3/2:ℝ) - (∑ i, γ i : ℕ)) * E
  wave : ∀ (θ : Sphere) (b : Frame θ) (γ : MultiIndex 3) (k : ℕ), ∑ i, γ i + k ≤ 4 →
    length b (mixed (Exterior.Phase.wave d t) γ k x θ) ≤
      C₆ * ((2:ℝ)^j)^(-(3/2:ℝ) - (∑ i, γ i : ℕ)) * E
  metric : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 →
    ‖derivs axis γ (fun y => d.g (t,y) - 1) x‖ ≤ B * E

/-- Step 1 of `st:fd147-3:exterior`. For `η ≤ min(1,η_ext)` one sequence on the dyadic numbers
controls the fields of the product and the phase `u_-` on every shell which meets `|x| > R₀`, with
the order-six constant `C₆` of the phase witnesses and the order-four constant of the coefficient
witnesses. -/
theorem exists_shell_bounds (hη : X.record.q.η ≤ min 1 C.ηext) :
    ∃ (e : ℕ → ℝ) (h : Exterior.Input C.ext.par X.record.q.η (X.T.slab.cartesian e)) (E : ℤ → ℝ),
      Envelope C.R₀ ((C.ext.par.K + √2) * X.record.q.η) E ∧
      ∀ t ∈ Icc 0 X.S, ∀ j : ℤ, ∀ x ∈ outside C.R₀, x ∈ shell j →
        ShellBounds (X.flat h) (C.ext.C 6) (C.ext.coef 4) t j (E j) x := by
  obtain ⟨e,he,-,h⟩ := X.exterior_records hη
  obtain ⟨hp,hc,hf,hm,hn⟩ := h _ (.inr rfl)
  set η := X.record.q.η
  have h0 (j : ℕ) : 0 ≤ enlargedEnvelope η e j := Exterior.enlargedEnvelope_nonneg he j
  have hη₀ : 0 ≤ η := hp.input.small.1
  refine ⟨e,hp.input,dyadicExtend C.ext.jE (enlargedEnvelope η e),
    dyadicExtend_envelope _ _ h0 fun F => ?_,fun t ht j x hx hj => ?_⟩
  · have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num)
      (⟨enlargedEnvelope η e,hm⟩ : lp (fun _ : ℕ => ℝ) 2) F
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] at h1
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  obtain ⟨n,hJ,rfl⟩ := shell_index (J := C.ext.jE) C.start hx hj
  have hR := Exterior.radius_pos n
  have hE : radius C.ext.jE ≤ radius n := pow_le_pow_right₀ one_le_two hJ
  have hb : radius C.ext.jb ≤ radius n := by
    linarith [C.ext.far,Exterior.radius_pos C.ext.jb]
  have h1 : (1:ℝ) ≤ radius n := one_le_pow₀ one_le_two
  have hr : (2:ℝ)^(n:ℤ) = radius n := zpow_natCast _ _
  have hl : radius n ≤ ‖x‖ := hr ▸ hj.1
  have hu : ‖x‖ ≤ 2 * radius n := hr ▸ hj.2.le
  have hl' : 7 * radius n / 8 ≤ ‖x‖ := by linarith
  have hu' : ‖x‖ ≤ 9 * radius n / 4 := by linarith
  rw [dyadicExtend_nat _ hJ]
  have hz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space × Sphere → F)
      {θ : Sphere} (b : Frame θ) (γ : MultiIndex 3) (k : ℕ) :
      0 ≤ length b (mixed f γ k x θ) := Real.sqrt_nonneg _
  refine ⟨h0 n,hr ▸ h1,fun θ b γ k hk => ?_,fun θ b γ k hk => ?_,fun γ hγ => ?_⟩
  · rw [hr]
    have h2 := ((hf n hE).1 6 (by norm_num)).bounds t ht x hl' hu' θ b γ k hk
    exact ⟨⟨(le_add_of_nonneg_right (hz _ b γ k)).trans h2.1,
      (le_add_of_nonneg_left (hz _ b γ k)).trans h2.1⟩,h2.2⟩
  · rw [hr]
    exact (hf n hE).2.wave t ht x hl' hu' θ b γ k hk
  · have hx' : x ∈ Exterior.buffer (radius n) 3 :=
      (Exterior.nested hR.le).1 ⟨hl,hu⟩
    have h2 := ((hc n hb 4 _ subset_rfl).1).forms t ht
    have he' : (X.T.slab.cartesian e).enlarged η n =
        radius n ^ (-(1/2:ℝ)) * enlargedEnvelope η e n := Exterior.PhaseScales.enlarged_eq _ _ _
    have h3 := (scaled_term hR ((X.T.slab.cartesian e).spatial t - 1) (γ := γ) hγ hx').trans
      (le_self_add.trans h2)
    have hc₀ : 0 ≤ C.ext.coef 4 := (C.ext.coefficients.positive 4).le
    have hp₀ : radius n ^ (-(1/2:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    rw [he',ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₀
      (mul_nonneg (Real.rpow_nonneg hR.le _) (h0 n)))] at h3
    rw [derivs_axis]
    refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := degree γ) h1)).trans
      (h3.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h0 n) hp₀) hc₀))

end PrefixData.Base

end Curvature.Aggregation
