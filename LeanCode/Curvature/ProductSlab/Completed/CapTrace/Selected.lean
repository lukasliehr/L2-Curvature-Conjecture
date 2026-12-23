import Curvature.Initial.SelectedInverse
import Curvature.ProductSlab.Completed.CapTrace.Trace

/-!
# The selected cap map on one sign

For the callers of `st:wave:cap-trace`. Item (0) of `st:active-inverse:selected:main`, applied to
a spectral pair with one annular entry and one zero entry, gives the pair `y_f` of the cap trace
lemma as a class of `Ḣ¹(dx) × L²(dx)` with the energies E, E_g and the extended second norms D, D_g
bounded by the constant of the selected cap map. The phases are `p₊ = -U(x,-ω)`, `p₋ = U(x,ω)`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Strichartz.CapTrace

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Initial.CauchyRows (Rows X X₂ power rep scale square value)
open Initial.Differentiate (T radial)
open Initial.EnergyMap (cost synthesis)
open Initial.Inversion (Data Seed p)
open Initial.SelectedInverse (Invertible Realization Result)
open Optical.NormalData (minus plus signs)
open Parabolic.Graph (Field)
open Restart.Completed (Energy length)
open RicciCoordinates (field)
open Sobolev (axis)

/-- The factor `c^g_σ = |d_xp_σ|_g` of the cap map is the speed of its phase. -/
theorem speed_eq (g : Field) (V : Seed) (σ : Sign) (z : Space × Sphere) :
    Initial.Inversion.c g V σ z = speed g (p V σ) z := by
  rw [Initial.Inversion.c,Initial.Inversion.square_eq,speed,length]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [field,inv_form,Initial.Inversion.q_entry,Initial.Inversion.q_entry,real_inner_comm]
  rfl

/-- The place of a sign in the ordered pair `(+,-)`. -/
def slot (σ : Sign) : Fin 2 := if σ.val = 1 then 0 else 1

theorem slot_plus : slot plus = 0 := if_pos rfl

theorem slot_minus : slot minus = 1 := if_neg (by norm_num [minus])

/-- The norm of a pair with one entry. -/
theorem single_norm {v : FIO.H} {k : Fin 2} {F : Space → ℂ}
    (h : ∀ i, (v i : Space → ℂ) =ᵐ[volume] if i = k then F else 0) :
    ‖v‖ₑ = eLpNorm F 2 volume := by
  have h₀ (i : Fin 2) (hi : i ≠ k) : v i = 0 := by
    have hz := h i
    rw [if_neg hi] at hz
    exact Lp.ext (hz.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  have h₁ : ‖v‖ = ‖v k‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [FIO.pair_norm]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [h₀ 1 (by decide),norm_zero,zero_pow two_ne_zero,add_zero]
    · rw [h₀ 0 (by decide),norm_zero,zero_pow two_ne_zero,zero_add]
  have h₂ := h k
  rw [if_pos rfl] at h₂
  rw [← ofReal_norm,h₁,ofReal_norm,Lp.enorm_def,eLpNorm_congr_ae h₂]

theorem radial_smul (m : ℕ) (f : Space → ℂ) :
    (fun ξ => ‖ξ‖ ^ m • f ξ) = radialPower m f := funext fun ξ => by
  rw [Complex.real_smul,Complex.ofReal_pow,radialPower]

variable {f : Space → ℂ} (hf : Annular f)
include hf

/-- An annular class in one slot belongs to both weighted spaces. -/
theorem exists_row (k : Fin 2) : ∃ x : X₂,
    (∀ i, rep (value x) i =ᵐ[volume] if i = k then f else 0) ∧
    ‖scale (value x)‖ₑ = spectralNorm (radialPower 1 f) ∧
    ‖power x‖ₑ = spectralNorm (radialPower 2 f) := by
  have hs (m : ℕ) (i : Fin 2) : (fun ξ => ‖ξ‖ ^ m • (if i = k then f else 0 : Space → ℂ) ξ) =
      if i = k then radialPower m f else 0 := by
    split_ifs
    · exact radial_smul m f
    · exact funext fun ξ => smul_zero _
  have hm (m : ℕ) (i : Fin 2) :
      MemLp (fun ξ => ‖ξ‖ ^ m • (if i = k then f else 0 : Space → ℂ) ξ) 2 volume := by
    rw [hs]
    split_ifs
    · exact ⟨radialPower_aestronglyMeasurable hf.memLp.1 m,radial_finite hf m⟩
    · exact MemLp.zero
  obtain ⟨x,hx,-⟩ := Initial.CauchyRows.of_rep (f := fun i => if i = k then f else 0)
    fun i => by simpa only [pow_one] using hm 1 i
  obtain ⟨z,rfl⟩ := (Initial.CauchyRows.order_iff_mem x).mpr fun i =>
    (hm 2 i).ae_eq ((hx i).mono fun ξ h => congrArg (‖ξ‖ ^ 2 • ·) h.symm)
  refine ⟨z,hx,single_norm (k := k) fun i => ?_,?_⟩
  · filter_upwards [Initial.CauchyRows.rep_recover (value z) i,hx i] with ξ h₁ h₂
    rw [h₁,h₂]
    exact (congrArg (· • (if i = k then f else 0 : Space → ℂ) ξ) (pow_one ‖ξ‖).symm).trans
      (congrFun (hs 1 i) ξ)
  · rw [← ofReal_norm,← square.norm_map,ofReal_norm]
    refine single_norm (k := k) fun i => ?_
    filter_upwards [Initial.CauchyRows.square_recover z i,hx i] with ξ h₁ h₂
    rw [h₁,h₂]
    exact congrFun (hs 2 i) ξ

/-- Item (0) of the selected cap theorem for one sign: the pair `y_f` of `st:wave:cap-trace` for
the phase `p_σ` is an energy class with the constant of the cap map. -/
theorem realization_bound {g h : Field} {V : Seed} {D : Data g h V (3/2)} {r : Rows D 4}
    (H : Realization D r) (σ : Sign) :
    ∃ y : Energy, CapBounded g σ.val (p V σ) f (Real.toNNReal (cost 4)) y := by
  obtain ⟨x,hx,h₁,h₂⟩ := exists_row hf (slot σ)
  obtain ⟨r₁,R,hr,hR,hA⟩ := hf.support
  have hb : Initial.CauchyOrigin.Bounded R (value x) := fun i => by
    filter_upwards [hx i,hA] with ξ hξ ha hn
    rw [hξ]
    split_ifs
    · exact ha fun h => hn.not_ge h.2
    · rfl
  have hq := H.original (hr.trans hR) hb
  have zero (q : Seed) (b : Initial.Inversion.Amplitude) : T q b 0 = 0 := by
    funext y
    refine (congrArg (Initial.Differentiate.normalization • ·) (integral_eq_zero_of_ae
      (Eventually.of_forall fun ξ => ?_))).trans (smul_zero _)
    simp [Initial.Differentiate.integrand]
  have rad {a b : Space → ℂ} (h : a =ᵐ[volume] b) : radial a =ᵐ[volume] radial b :=
    h.mono fun ξ e => congrArg ((‖ξ‖:ℂ) * ·) e
  have rz : radial 0 = 0 := funext fun ξ => mul_zero _
  have hc : Initial.CauchyOrigin.speed g V σ = fun z => (speed g (p V σ) z : ℂ) :=
    funext fun z => congrArg Complex.ofReal (speed_eq g V σ z)
  have hC (N : ℝ≥0∞) : ENNReal.ofReal (cost 4) * N = (Real.toNNReal (cost 4) : ℝ≥0) * N := rfl
  refine ⟨synthesis r (value x),hq.position_ae.trans (.of_eq ?_),
    hq.velocity_ae.trans (.of_eq ?_),?_,?_⟩
  · have e₀ := Initial.Differentiate.congr (p V plus) Initial.CauchyOrigin.positionAmplitude (hx 0)
    have e₁ := Initial.Differentiate.congr (p V minus) Initial.CauchyOrigin.positionAmplitude (hx 1)
    rw [Initial.CauchyOrigin.position,e₀,e₁]
    rcases signs σ with rfl | rfl
    · rw [slot_plus,if_pos rfl,if_neg (by decide),zero,add_zero]
      rfl
    · rw [slot_minus,if_neg (by decide),if_pos rfl,zero,zero_add]
      rfl
  · have e₀ := Initial.Differentiate.congr (p V plus) (Initial.CauchyOrigin.speed g V plus)
      (rad (hx 0))
    have e₁ := Initial.Differentiate.congr (p V minus) (Initial.CauchyOrigin.speed g V minus)
      (rad (hx 1))
    rw [Initial.CauchyOrigin.velocity,e₀,e₁,velocity,← hc]
    rcases signs σ with rfl | rfl
    · rw [slot_plus,if_pos rfl,if_neg (by decide),rz,zero,sub_zero]
      simp [plus]
    · rw [slot_minus,if_neg (by decide),if_pos rfl,rz,zero,zero_sub,smul_neg,← neg_smul]
      simp [minus]
  · exact (H.estimates.forward (value x)).trans_eq (by rw [h₁,hC])
  · have h := H.estimates.forward₂ x
    rw [H.forward] at h
    exact h.trans_eq (by rw [h₂,hC])

/-- The same for the seed U of the selected theorem, with `p₊ = -U(x,-ω)` and `p₋ = U(x,ω)`. -/
theorem selected_bound {g h : Field} {U : Seed} (H : Result g h U) :
    (∃ y : Energy, CapBounded g 1 (fun z => -U (z.1,-z.2)) f (Real.toNNReal (cost 4)) y) ∧
      ∃ y : Energy, CapBounded g (-1) U f (Real.toNNReal (cost 4)) y := by
  obtain ⟨d,r,hr⟩ := H.inverse
  have h₁ := realization_bound hf hr plus
  have h₂ := realization_bound hf hr minus
  rw [H.orientation.1] at h₁
  rw [H.orientation.2] at h₂
  exact ⟨h₁,h₂⟩

end Curvature.Strichartz.CapTrace
