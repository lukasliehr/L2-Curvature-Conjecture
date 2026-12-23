import Curvature.Aggregation.SpectralSum.ShellSplit

/-!
# The pairings with the difference of the tests and with a divergence

For Lemma `st:fd147-1:localized-pairing`. With `B_j = ρY_j` the scalar smoothing lemma bounds
`∑_j|∫Y_j conj(G-G_j) dV₀|` by `C(∑_jℓ_j²‖D_x(ρY_j)‖²)^{1/2}‖G‖`. The integral of `div J conj f` for
a vector output `J` and a test `f` with bounded support is, after integration by parts on the
slices, at most `C‖J‖₀‖D_xf‖₀`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.Buffer (SliceFrame)
open ScalarSmoothing (SpaceBounded len len_pos)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower radialPower)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- `∑_j|∫Y_j conj(G-G_j) dV₀| ≤ C(∑_jℓ_j²‖D_x(ρY_j)‖²)^{1/2}‖G‖`. -/
theorem difference_pairing {Y : ℕ → ℝ × Space → ℂ} {G : ℝ × Space → ℂ}
    (hY : ∀ j, SpaceC1 S (Y j) ∧ SpaceBounded S (Y j)) (hG : SpaceC1 S G) (h0 : SpaceBounded S G)
    (n : ℕ) : ∑ j ∈ Finset.range (n+1), ‖∫ x, Y j x * conj (G x - smoothed G j x) ∂X.dV₀‖ₑ ≤
      ENNReal.ofReal testConstant * (∑ j ∈ Finset.range (n+1), (ENNReal.ofReal (len j) *
        eLpNorm (cartSlope fun x => (X.rho x : ℂ) * Y j x) 2 (slabMeasure S)) ^ 2) ^ (1/2 : ℝ) *
          eLpNorm G 2 (slabMeasure S) := by
  have h1 := (testKernel.smoothing.choose_spec.2 S n G (fun j x => (X.rho x : ℂ) * Y j x)
    X.datum.pos X.datum.le_one hG h0 fun j _ => ⟨X.rho_space.mul (hY j).1,(hY j).2.choose,
      fun x hx h => (congrArg ((X.rho x : ℂ) * ·) ((hY j).2.choose_spec x hx h)).trans
        (mul_zero _)⟩).2
  have h2 (j : ℕ) : ∫ x, Y j x * conj (G x - smoothed G j x) ∂X.dV₀ =
      ∫ x, (X.rho x : ℂ) * Y j x * conj (G x - smoothed G j x) ∂slabMeasure S := by
    rw [X.integral_flat,ScalarSmoothing.slabMeasure_eq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Complex.real_smul,mul_assoc]
  simp only [h2,mul_pow,← ENNReal.ofReal_pow (len_pos _).le]
  exact h1

/-- The derivatives along an adapted frame are controlled by the Cartesian derivative. -/
theorem frame_slope_le (F : SliceFrame X.datum.slab) {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S)
    (f : ℝ × Space → ℂ) (k : Fin 3) : ‖spaceD f x (F.E k x)‖ ≤ 3 * C.K * cartSlope f x := by
  have hK : 0 ≤ C.K := zero_le_one.trans C.one_le_K
  have h1 (i : Fin 3) : ‖spaceD f x (unitVec i)‖ ≤ cartSlope f x :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun i => ‖spaceD f x (unitVec i)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  conv_lhs => rw [← sum_unitVec (F.E k x)]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C.K * cartSlope f x)
    fun i _ => ?_).trans_eq ?_)
  · rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (X.frame_le F hx k i) (h1 i) (norm_nonneg _) hK
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

/-- `|∫div J conj f dV₀| ≤ 9K‖J‖₀‖D_xf‖₀` for `J = A_{zN}h` and a test `f` with bounded support. -/
theorem divergence_pairing (F : SliceFrame X.datum.slab) {z : ℝ × Space → Sphere → ℝ}
    (hz : SmoothAmp S z) {δ B : ℝ} (hδ : 0 < δ) {h : Space → ℂ} (d : Datum (band δ B) h)
    {f : ℝ × Space → ℂ} (hf : SpaceC1 S f) (h0 : SpaceBounded S f) :
    ‖∫ x, complexDiv X.datum.slab (X.vectorOut z h) x * conj (f x) ∂X.dV₀‖ₑ ≤
      eLpNorm (fun x => vecLength X.datum.slab x (X.vectorOut z h x)) 2 X.dV₀ *
        (ENNReal.ofReal (9 * C.K) * eLpNorm (cartSlope f) 2 X.dV₀) := by
  obtain ⟨R,hR⟩ := h0
  have hK : 0 ≤ C.K := zero_le_one.trans C.one_le_K
  let g : Fin 3 → ℝ × Space → ℂ := fun k =>
    X.out (fun x θ => z x θ * X.datum.slab.slice x (X.N x θ) (F.E k x)) h
  have hh : Integrable h := d.integrable (band_support hδ)
  have hg (k : Fin 3) : SpaceC1 S (g k) :=
    (X.out_regular hδ (hz.mul (X.component_smooth F k)) d).1
  have hv (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) :
      vecLength X.datum.slab x (X.vectorOut z h x) ^ 2 = ∑ k, ‖g k x‖ ^ 2 :=
    X.vectorOut_frame F hz hx hh
  have h1 := X.frame_parts F hf (X.vectorOut_regular hδ hz d) hR (g := g)
    fun x hx i => X.vectorOut_expand F hz hx hh i
  have hib : SmoothAmp S fun x θ => (X.b x θ)⁻¹ :=
    X.lapse_smooth.inv fun x hx θ => (X.lapse_pos hx θ).ne'
  have hD : ContinuousOn (complexDiv X.datum.slab (X.vectorOut z h)) (closedSlab S) := by
    refine ContinuousOn.congr (f := fun x => X.out (X.divN z) h x - Complex.I *
      X.out (fun x θ => (X.b x θ)⁻¹ * z x θ) (radialPower 1 h) x) ?_
        fun x hx => X.vectorOut_div hδ hz d hx.1
    exact (X.out_regular hδ (X.divN_smooth hz) d).1.continuousOn.sub (continuousOn_const.mul
      (X.out_regular hδ (hib.mul hz) (radial_band d 1).1).1.continuousOn)
  have hE (k : Fin 3) : ContinuousOn (F.E k) (closedSlab S) := (X.frame_contDiff F k).continuousOn
  have i1 : Integrable (fun x => f x * conj (complexDiv X.datum.slab (X.vectorOut z h) x)) X.dV₀ :=
    X.flat_integrable (hf.continuousOn.mul (Complex.continuous_conj.comp_continuousOn hD))
      ⟨R,fun x hx h => (congrArg (· * _) (hR x hx h)).trans (zero_mul _)⟩
  have i2 : Integrable (fun x => ∑ k, spaceD f x (F.E k x) * conj (g k x)) X.dV₀ :=
    X.flat_integrable (continuousOn_finsetSum _ fun k _ => (hf.derivative.clm_apply (hE k)).mul
      (Complex.continuous_conj.comp_continuousOn (hg k).continuousOn))
      ⟨R,fun x hx h => Finset.sum_eq_zero fun k _ => by
        rw [spaceD_off hR hx h]
        exact zero_mul _⟩
  rw [integral_add i1 i2] at h1
  have h2 : ∫ x, complexDiv X.datum.slab (X.vectorOut z h) x * conj (f x) ∂X.dV₀ =
      conj (∫ x, f x * conj (complexDiv X.datum.slab (X.vectorOut z h) x) ∂X.dV₀) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul,Complex.conj_conj]
    exact mul_comm _ _
  rw [h2,eq_neg_of_add_eq_zero_left h1,map_neg,enorm_neg,← ofReal_norm,Complex.norm_conj,
    ofReal_norm]
  have ha : AEStronglyMeasurable (fun x => vecLength X.datum.slab x (X.vectorOut z h x)) X.dV₀ := by
    have h3 : ContinuousOn (fun x => √(∑ k, ‖g k x‖ ^ 2)) (closedSlab S) :=
      (continuousOn_finsetSum _ fun k _ => (hg k).continuousOn.norm.pow 2).sqrt
    refine (X.slab_aesm h3).1.congr (X.flat_mem.mono fun x hx => ?_)
    exact (congrArg Real.sqrt (hv x hx)).symm.trans (Real.sqrt_sq (vecLength_nonneg _ _))
  have hb : AEStronglyMeasurable (fun x => 9 * C.K * cartSlope f x) X.dV₀ := by
    refine (X.slab_aesm (continuousOn_const.mul (ContinuousOn.sqrt ?_))).1
    exact continuousOn_finsetSum _ fun i _ =>
      (hf.derivative.clm_apply continuousOn_const).norm.pow 2
  refine (integral_le_pair ha hb (X.flat_mem.mono fun x hx => ?_)).trans (mul_le_mul' le_rfl ?_)
  · have hV := vecLength_nonneg X.datum.slab (x := x) (X.vectorOut z h x)
    have hs := cartSlope_nonneg f x
    have h3 (k : Fin 3) : ‖g k x‖ ≤ vecLength X.datum.slab x (X.vectorOut z h x) := by
      refine le_of_sq_le_sq ((Finset.single_le_sum (f := fun k => ‖g k x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq (hv x hx).symm) hV
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 3 * C.K * cartSlope f x *
      vecLength X.datum.slab x (X.vectorOut z h x)) fun k _ => ?_).trans_eq ?_)
    · rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (X.frame_slope_le F hx f k) (h3 k) (norm_nonneg _) (by positivity)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 9 * C.K)]

end SignedPrefix

end Curvature.Aggregation
