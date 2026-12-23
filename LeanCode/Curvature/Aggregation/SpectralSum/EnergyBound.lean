import Curvature.Aggregation.SpectralSum.SlabParts

/-!
# The energy inequality for a vector output

For Lemma `st:fd147-1:tensor-annuli`, step 3. If `dW(E_k) = R_k - iG_k` and the integral of
`W conj(d) + ∑_kdW(E_k)conj(G_k)` vanishes, then `∑_k‖G_k‖² ≤ ‖W‖‖d‖ + ∑_k‖R_k‖‖G_k‖` by the
Cauchy--Schwarz inequality, which bounds every `‖G_k‖`. The own norm of an amplitude bounds its
output on a shell by the coarea estimate, and a bound for all powers of `b-1` persists after
multiplication by `b` and `b⁻¹`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.Buffer (SliceFrame)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower radialPower)
open TensorCoarea (moment)

namespace SpectralSum

section Hilbert

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℂ}

/-- The pairing `∫f conj(g)` is the inner product of the classes. -/
theorem pair_inner (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y => f y * conj (g y)) μ ∧
      ∫ y, f y * conj (g y) ∂μ = inner ℂ (hg.toLp g) (hf.toLp f) := by
  have h1 : (fun y => inner ℂ ((hg.toLp g : Lp ℂ 2 μ) y) ((hf.toLp f : Lp ℂ 2 μ) y)) =ᵐ[μ]
      fun y => f y * conj (g y) := by
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with y h2 h3
    rw [h2,h3,RCLike.inner_apply]
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr h1,
    (integral_congr_ae h1).symm.trans (L2.inner_def (𝕜 := ℂ) _ _).symm⟩

/-- If `T ≤ s² + r∑N_k` for `T = ∑N_k²` then every `N_k` is at most `3r+s`. -/
theorem three_squares {N : Fin 3 → ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ∑ k, N k ^ 2 ≤ s ^ 2 + r * ∑ k, N k) (k : Fin 3) : N k ≤ 3 * r + s := by
  set T := ∑ k, N k ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 (i : Fin 3) : N i ≤ √T := Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun k => N k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have h2 : ∑ k, N k ≤ 3 * √T := by
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have h3 : √T * √T ≤ s ^ 2 + 3 * r * √T := by
    rw [Real.mul_self_sqrt hT0]
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left h2 hr
    linarith
  refine (h1 k).trans (not_lt.mp fun h4 => ?_)
  have h5 : 0 ≤ √T := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hr hs,mul_nonneg h5 hs]

/-- **The energy inequality.** -/
theorem energy_bound {W d : Y → ℂ} {R G : Fin 3 → Y → ℂ} {r s : ℝ} (hW : MemLp W 2 μ)
    (hd : MemLp d 2 μ) (hR : ∀ k, MemLp (R k) 2 μ) (hG : ∀ k, MemLp (G k) 2 μ)
    (h : ∫ y, (W y * conj (d y) + ∑ k, (R k y - Complex.I * G k y) * conj (G k y)) ∂μ = 0)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : ∀ k, eLpNorm (R k) 2 μ ≤ ENNReal.ofReal r)
    (h2 : eLpNorm W 2 μ * eLpNorm d 2 μ ≤ ENNReal.ofReal (s ^ 2)) (k : Fin 3) :
    eLpNorm (G k) 2 μ ≤ ENNReal.ofReal (3 * r + s) := by
  let w := hW.toLp W
  let e := hd.toLp d
  let ρ : Fin 3 → Lp ℂ 2 μ := fun k => (hR k).toLp (R k)
  let g : Fin 3 → Lp ℂ 2 μ := fun k => (hG k).toLp (G k)
  have hwd := pair_inner hW hd
  have hRG (k : Fin 3) := pair_inner (hR k) (hG k)
  have hGG (k : Fin 3) := pair_inner (hG k) (hG k)
  have h3 (k : Fin 3) (y : Y) : (R k y - Complex.I * G k y) * conj (G k y) =
      R k y * conj (G k y) - Complex.I * (G k y * conj (G k y)) := by ring
  simp only [h3] at h
  have h4 (k : Fin 3) : Integrable (fun y => R k y * conj (G k y) -
      Complex.I * (G k y * conj (G k y))) μ := (hRG k).1.sub ((hGG k).1.const_mul _)
  have h5 (k : Fin 3) : ∫ y, (R k y * conj (G k y) - Complex.I * (G k y * conj (G k y))) ∂μ =
      inner ℂ (g k) (ρ k) - Complex.I * inner ℂ (g k) (g k) := by
    rw [integral_sub (hRG k).1 ((hGG k).1.const_mul _),integral_const_mul,(hRG k).2,(hGG k).2]
  rw [integral_add hwd.1 (integrable_finsetSum _ fun k _ => h4 k),
    integral_finsetSum _ fun k _ => h4 k,hwd.2] at h
  simp only [h5] at h
  have h6 (k : Fin 3) : inner ℂ (g k) (g k) = ((‖g k‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h7 : Complex.I * ((∑ k, ‖g k‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ e w + ∑ k, inner ℂ (g k) (ρ k) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at h
    simp only [h6] at h
    push_cast
    push_cast at h
    linear_combination -h
  have h8 : ‖g k‖ ≤ 3 * r + s := by
    refine three_squares (N := fun k => ‖g k‖) hr hs ?_ k
    have h9 : ∑ k, ‖g k‖ ^ 2 = ‖Complex.I * ((∑ k, ‖g k‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hρ (k : Fin 3) : ‖ρ k‖ ≤ r := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hr (h1 k)
    have hwe : ‖e‖ * ‖w‖ ≤ s ^ 2 := by
      rw [Lp.norm_toLp,Lp.norm_toLp,← ENNReal.toReal_mul,mul_comm (eLpNorm d 2 μ)]
      exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg s) h2
    rw [h9,h7,Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm e w).trans hwe)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
    refine (norm_inner_le_norm (g k) (ρ k)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hρ k) (norm_nonneg _)
  rw [Lp.norm_toLp] at h8
  exact (ENNReal.le_ofReal_iff_toReal_le (hG k).2.ne (by positivity)).mpr h8

end Hilbert

/-! ### Data on one shell -/

variable {j : ℕ} {h : Space → ℂ}

/-- The two shifted data on a shell. -/
theorem octave_shift (d : Datum (octave j) h) :
    (Datum (octave j) (inversePower 1 h) ∧ eLpNorm (inversePower 1 h) 2 volume ≤
      ENNReal.ofReal ((2^j)⁻¹) * eLpNorm h 2 volume) ∧
    (Datum (octave j) (radialPower 1 h) ∧ eLpNorm (radialPower 1 h) 2 volume ≤
      ENNReal.ofReal (2 * 2^j) * eLpNorm h 2 volume) := by
  have hδ : (0:ℝ) < 2^j := by positivity
  have d' := d.mono (octave_band j)
  obtain ⟨h1,h2⟩ := inverse_band hδ d' 1
  obtain ⟨h3,h4⟩ := radial_band d' 1
  rw [pow_one] at h2 h4
  refine ⟨⟨⟨h1.borel,fun ξ hξ => ?_,h1.square⟩,h2⟩,⟨h3.borel,fun ξ hξ => ?_,h3.square⟩,h4⟩
  · rw [inversePower,d.off ξ hξ,mul_zero]
  · rw [radialPower,d.off ξ hξ,mul_zero]

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {z : ℝ × Space → Sphere → ℝ} {G δ B R : ℝ} {h : Space → ℂ}

variable {X} in
/-- The coarea estimate for an amplitude with finite own norm, at `h` and at `λ⁻¹h`. -/
theorem Own.out_band (hz : X.Own z G) (hδ : 0 < δ) (d : Datum (band δ B) h) :
    eLpNorm (X.out z h) 2 X.dV₀ ≤
        ENNReal.ofReal (4 * Real.pi * G * B) * eLpNorm h 2 volume ∧
      eLpNorm (X.out z (inversePower 1 h)) 2 X.dV₀ ≤
        ENNReal.ofReal (4 * Real.pi * G) * eLpNorm h 2 volume := by
  have hG := hz.nonneg
  have h0 : 0 ≤ 4 * Real.pi := by positivity
  constructor
  · obtain ⟨h1,h2⟩ := band_moment d
    refine (X.out_coarea hz.smooth (d.integrable (band_support hδ)) h1).trans ?_
    have h3 : ENNReal.ofReal (4 * Real.pi * G * B) =
        ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal G * ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_mul h0,← ENNReal.ofReal_mul (mul_nonneg h0 hG)]
    rw [h3,mul_assoc (_ * _)]
    exact mul_le_mul' (mul_le_mul' le_rfl hz.le) h2
  · obtain ⟨h1,h2⟩ := inverse_moment hδ d
    refine (X.out_coarea hz.smooth ((inverse_band hδ d 1).1.integrable (band_support hδ))
      h1).trans ?_
    rw [ENNReal.ofReal_mul (p := 4 * Real.pi) h0]
    exact mul_le_mul' (mul_le_mul' le_rfl hz.le) h2

/-- The bounds for all powers of `b-1` persist for the amplitudes with a factor `b` or `b⁻¹`. -/
theorem lapse_shift (hδ : 0 < δ) (d : Datum (band δ B) h) (hz : X.Own z G) {Q : ℝ} (hQ : 0 ≤ Q)
    (h0 : ∀ m : ℕ, eLpNorm (X.out (fun x θ => (X.b x θ - 1) ^ m * z x θ) h) 2 X.dV₀ ≤
      ENNReal.ofReal (Q * X.e m) * eLpNorm h 2 volume) (m : ℕ) :
    eLpNorm (X.out (fun x θ => X.b x θ * ((X.b x θ - 1) ^ m * z x θ)) h) 2 X.dV₀ ≤
        ENNReal.ofReal (2 * Q * X.e m) * eLpNorm h 2 volume ∧
      eLpNorm (X.out (fun x θ => (X.b x θ)⁻¹ * ((X.b x θ - 1) ^ m * z x θ)) h) 2 X.dV₀ ≤
        ENNReal.ofReal (2 * Q * X.e m) * eLpNorm h 2 volume := by
  have hη := X.size.1.le
  have hN : eLpNorm h 2 volume = ENNReal.ofReal (eLpNorm h 2 volume).toReal :=
    (ENNReal.ofReal_toReal d.square.2.ne).symm
  set N := (eLpNorm h 2 volume).toReal with hN'
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have he (m : ℕ) : X.e m = η * (1/64) ^ m := rfl
  have h1 (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : ENNReal.ofReal (a * X.e m) * ENNReal.ofReal N =
      ENNReal.ofReal (a * η * N * (1/64) ^ m) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (X.e_pos m).le),he]
    congr 1
    ring
  have h2 := X.out_lapse hz.smooth (d.integrable (band_support hδ)) (band_moment d).1 hz.finite
    (Q := Q * η * N) (by positivity) (fun m => by
      have h3 := h0 m
      rwa [hN,h1 Q hQ] at h3) m
  rw [hN,h1 (2 * Q) (by positivity)]
  have h3 : 2 * (Q * η * N * (1/64) ^ m) = 2 * Q * η * N * (1/64) ^ m := by ring
  rwa [h3] at h2

/-- Integration by parts for a complex field given by its components in an adapted frame. -/
theorem frame_parts (F : SliceFrame X.datum.slab) {f : ℝ × Space → ℂ} {J : ℝ × Space → CSpace}
    {g : Fin 3 → ℝ × Space → ℂ} (hf : SpaceC1 S f) (hJ : ∀ i, SpaceC1 S fun x => J x i)
    (h0 : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ → f x = 0)
    (hg : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ i, J x i = ∑ k, (F.E k x i : ℂ) * g k x) :
    ∫ x, (f x * conj (complexDiv X.datum.slab J x) +
      ∑ k, spaceD f x (F.E k x) * conj (g k x)) ∂X.dV₀ = 0 := by
  refine Eq.trans (integral_congr_ae (X.flat_mem.mono fun x hx => ?_)) (X.slab_parts hf hJ h0)
  refine congrArg (fun t => f x * conj (complexDiv X.datum.slab J x) + t) ?_
  have h1 (k : Fin 3) : spaceD f x (F.E k x) = ∑ i, (F.E k x i : ℂ) * spaceD f x (unitVec i) := by
    conv_lhs => rw [← sum_unitVec (F.E k x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,Complex.real_smul]
  simp only [h1,hg x hx,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end SignedPrefix

end Curvature.Aggregation
