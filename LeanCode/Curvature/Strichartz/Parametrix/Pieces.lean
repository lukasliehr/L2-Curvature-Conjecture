import Curvature.Restart.Completed.Annular.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Frequency pieces

Definition `st:improve2B:pieces`. The profile θ is one on `[0,1]` and is extended by one to
negative arguments, so that it is smooth on the line. The low cutoff is `φ(λ) = θ(2λ)` and the band
cutoff is `ψ(λ) = θ(λ) - θ(2λ)`. Spectral data are Borel functions which are square integrable and
vanish almost everywhere off a compact annulus.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strichartz

open Sobolev (Domain)
open Angular (Sphere)
open Restart.Completed.Annular (waveIntegral waveIntegral_smooth LocallyExtends)

/-- A smooth nonincreasing function equal to one on `[0,1]` and to zero on `[2,∞)`. -/
structure Profile where
  θ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ θ
  antitone : Antitone θ
  one : ∀ r ≤ 1, θ r = 1
  zero : ∀ r, 2 ≤ r → θ r = 0

namespace Profile

/-- One such function. -/
def standard : Profile where
  θ r := Real.smoothTransition (2 - r)
  smooth := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  antitone _ _ h := Real.smoothTransition.monotone (by linarith)
  one r h := Real.smoothTransition.one_of_one_le (by linarith)
  zero r h := Real.smoothTransition.zero_of_nonpos (by linarith)

instance : Inhabited Profile := ⟨standard⟩

variable (P : Profile) {r : ℝ}

theorem range (r : ℝ) : P.θ r ∈ Icc (0:ℝ) 1 :=
  ⟨(P.zero _ (le_max_right r 2)).symm.trans_le (P.antitone (le_max_left _ _)),
    (P.antitone (min_le_left r 1)).trans_eq (P.one _ (min_le_right _ _))⟩

/-- The low cutoff φ. -/
def low (r : ℝ) : ℝ := P.θ (2 * r)

/-- The band cutoff ψ. -/
def band (r : ℝ) : ℝ := P.θ r - P.θ (2 * r)

theorem low_smooth : ContDiff ℝ ∞ P.low := P.smooth.comp (contDiff_const.mul contDiff_id)

theorem band_smooth : ContDiff ℝ ∞ P.band := P.smooth.sub P.low_smooth

theorem low_range (r : ℝ) : P.low r ∈ Icc (0:ℝ) 1 := P.range _

theorem low_one (h : r ≤ 1/2) : P.low r = 1 := P.one _ (by linarith)

theorem low_zero (h : 1 ≤ r) : P.low r = 0 := P.zero _ (by linarith)

theorem band_low (h : r ≤ 1/2) : P.band r = 0 := by
  rw [band,P.one _ (by linarith),P.one _ (by linarith),sub_self]

theorem band_high (h : 2 ≤ r) : P.band r = 0 := by
  rw [band,P.zero _ h,P.zero _ (by linarith),sub_self]

theorem band_range (r : ℝ) : P.band r ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_,(sub_le_self _ (P.range _).1).trans (P.range _).2⟩
  rcases le_total r 0 with h | h
  · exact (P.band_low (by linarith)).ge
  · exact sub_nonneg.mpr (P.antitone (by linarith))

theorem band_support : tsupport P.band ⊆ Icc (1/2) 2 := by
  refine closure_minimal (fun r hr => ?_) isClosed_Icc
  by_contra h
  rcases not_and_or.mp h with h | h
  · exact hr (P.band_low (not_le.mp h).le)
  · exact hr (P.band_high (not_le.mp h).le)

theorem low_support : tsupport P.low ⊆ Iic 1 :=
  closure_minimal (fun _ hr => not_lt.mp fun h => hr (P.low_zero h.le)) isClosed_Iic

/-- The band cutoff at the frequency `2^p`. -/
def scaled (p : ℤ) (r : ℝ) : ℝ := P.band ((2:ℝ) ^ (-p) * r)

theorem scaled_eq (p : ℤ) (r : ℝ) :
    P.scaled p r = P.θ ((2:ℝ) ^ (-p) * r) - P.θ ((2:ℝ) ^ (-(p-1)) * r) := by
  rw [scaled,band,show -(p - 1) = 1 + -p by ring,zpow_add₀ two_ne_zero,zpow_one,mul_assoc]

theorem scaled_range (p : ℤ) (r : ℝ) : P.scaled p r ∈ Icc (0:ℝ) 1 := P.band_range _

/-- Only frequencies comparable to `2^p` contribute to the band. -/
theorem scaled_zero {p : ℤ} (h : r ∉ Icc ((2:ℝ) ^ (p-1)) (2 ^ (p+1))) : P.scaled p r = 0 := by
  have hp : (0:ℝ) < 2 ^ p := zpow_pos two_pos p
  have he : (2:ℝ) ^ (-p) * r = r / 2 ^ p := by rw [zpow_neg,div_eq_inv_mul]
  rw [scaled,he]
  rcases not_and_or.mp h with h | h
  · refine P.band_low ((div_le_iff₀ hp).mpr ((not_le.mp h).le.trans_eq ?_))
    rw [zpow_sub₀ two_ne_zero,zpow_one]
    ring
  · refine P.band_high ((le_div_iff₀ hp).mpr (le_trans (le_of_eq ?_) (not_le.mp h).le))
    rw [zpow_add₀ two_ne_zero,zpow_one,mul_comm]

/-- The first telescoping sum. -/
theorem telescope (N : ℕ) (r : ℝ) :
    P.low r + ∑ p ∈ Finset.range (N+1), P.scaled p r = P.θ ((2:ℝ) ^ (-(N:ℤ)) * r) := by
  induction N with
  | zero =>
    rw [zero_add,Finset.sum_range_one,P.scaled_eq,low]
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,← add_assoc,ih,P.scaled_eq]
    push_cast
    rw [add_sub_cancel_right]
    ring

/-- The second telescoping sum. -/
theorem telescope_symm (N : ℕ) (r : ℝ) :
    ∑ p ∈ Finset.Icc (-(N:ℤ)) N, P.scaled p r =
      P.θ ((2:ℝ) ^ (-(N:ℤ)) * r) - P.θ ((2:ℝ) ^ (N+1) * r) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero,neg_zero,Finset.Icc_self,Finset.sum_singleton,P.scaled_eq]
    norm_num
  | succ N ih =>
    have he : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
        insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (Finset.Icc (-(N:ℤ)) N)) := by
      ext p
      simp only [Finset.mem_Icc,Finset.mem_insert]
      push_cast
      omega
    rw [he,Finset.sum_insert (by simp; omega),Finset.sum_insert (by simp),ih,P.scaled_eq,
      P.scaled_eq]
    push_cast
    rw [add_sub_cancel_right,neg_neg,show -(-((N:ℤ)+1) - 1) = ((N+1+1:ℕ):ℤ) by push_cast; ring,
      show ((N:ℤ)+1) = ((N+1:ℕ):ℤ) by push_cast; ring,zpow_natCast,zpow_natCast]
    ring

private theorem decay (r : ℝ) :
    Tendsto (fun N : ℕ => (2:ℝ) ^ (-(N:ℤ)) * r) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => ((2:ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := h.mul_const r
  rw [zero_mul] at this
  exact this.congr fun N => by rw [zpow_neg,zpow_natCast,inv_pow]

private theorem eventually_one (r : ℝ) : ∀ᶠ N : ℕ in atTop, P.θ ((2:ℝ) ^ (-(N:ℤ)) * r) = 1 :=
  ((decay r).eventually (Iic_mem_nhds (zero_lt_one' ℝ))).mono fun _ h => P.one _ h

/-- The inhomogeneous partition of unity. -/
theorem partition (r : ℝ) : HasSum (fun p : ℕ => P.scaled p r) (1 - P.low r) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun p => (P.scaled_range p r).1) _).mpr ?_
  refine (tendsto_add_atTop_iff_nat 1).mp (tendsto_const_nhds.congr' ?_)
  filter_upwards [P.eventually_one r] with N hN
  rw [← hN,← P.telescope N r,add_sub_cancel_left]

/-- The homogeneous partition of unity away from zero. -/
theorem partition_homogeneous (hr : 0 < r) : HasSum (fun p : ℤ => P.scaled p r) 1 := by
  have hs : (Function.support fun p : ℤ => P.scaled p r).Finite := by
    obtain ⟨a,ha⟩ := exists_int_lt (Real.logb 2 r - 1)
    obtain ⟨b,hb⟩ := exists_int_gt (Real.logb 2 r + 1)
    refine (Set.finite_Icc a b).subset fun p hp => ?_
    have h : r ∈ Icc ((2:ℝ) ^ (p-1)) (2 ^ (p+1)) := by
      by_contra h
      exact hp (P.scaled_zero h)
    have h₁ : (p:ℝ) - 1 ≤ Real.logb 2 r := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hr]
      have := h.1
      rwa [← Real.rpow_intCast,Int.cast_sub,Int.cast_one] at this
    have h₂ : Real.logb 2 r ≤ (p:ℝ) + 1 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two hr]
      have := h.2
      rwa [← Real.rpow_intCast,Int.cast_add,Int.cast_one] at this
    constructor
    · exact_mod_cast (show (a:ℝ) ≤ p by linarith)
    · exact_mod_cast (show (p:ℝ) ≤ b by linarith)
  have hN : ∀ᶠ N : ℕ in atTop, hs.toFinset ⊆ Finset.Icc (-(N:ℤ)) N := by
    obtain ⟨B,hB⟩ := (hs.toFinset.image Int.natAbs).bddAbove
    filter_upwards [eventually_ge_atTop B] with N hN p hp
    have := (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))).trans hN
    exact Finset.mem_Icc.mpr (by omega)
  have hz : ∀ᶠ N : ℕ in atTop, P.θ ((2:ℝ) ^ (N+1) * r) = 0 := by
    have h : Tendsto (fun N : ℕ => (2:ℝ) ^ (N+1) * r) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_add_atTop_nat 1)).atTop_mul_const hr
    exact (h.eventually_ge_atTop 2).mono fun _ h => P.zero _ h
  obtain ⟨N,h₁,h₂,h₃⟩ := (hN.and (hz.and (P.eventually_one r))).exists
  have he := P.telescope_symm N r
  rw [h₂,h₃,sub_zero] at he
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun p hp =>
    Function.notMem_support.mp fun h => hp (h₁ (hs.mem_toFinset.mpr h))

end Profile

/-- The spectral data: square integrable and zero almost everywhere off a compact annulus of
positive inner radius. This is a property of the class of the function. -/
structure Annular (f : Domain 3 → ℂ) : Prop where
  memLp : MemLp f 2 volume
  support : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
    ∀ᵐ ξ, ξ ∉ {ξ : Domain 3 | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂} → f ξ = 0

namespace Annular

variable {f f' : Domain 3 → ℂ}

theorem congr (h : Annular f) (he : f =ᵐ[volume] f') : Annular f' := by
  obtain ⟨r₁,r₂,h₁,h₂,hA⟩ := h.support
  refine ⟨h.memLp.ae_eq he,r₁,r₂,h₁,h₂,?_⟩
  filter_upwards [hA,he] with ξ h hξ h'
  rw [← hξ,h h']

theorem zero : Annular 0 := ⟨MemLp.zero,1,2,one_pos,one_lt_two,Eventually.of_forall fun _ _ => rfl⟩

/-- A bounded measurable multiplier preserves the class. -/
theorem mul (h : Annular f) {m : Domain 3 → ℂ} (hm : AEStronglyMeasurable m volume) {C : ℝ}
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) : Annular fun ξ => m ξ * f ξ := by
  obtain ⟨r₁,r₂,h₁,h₂,hA⟩ := h.support
  refine ⟨h.memLp.of_le_mul (hm.mul h.memLp.1) (.of_forall fun ξ => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))),r₁,r₂,h₁,h₂,?_⟩
  filter_upwards [hA] with ξ hξ h'
  rw [hξ h',mul_zero]

/-- A function supported in a compact annulus is a multiplier into the class. -/
theorem of_memLp (h : MemLp f 2 volume) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂)
    (hA : ∀ ξ, ξ ∉ {ξ : Domain 3 | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂} → f ξ = 0) : Annular f :=
  ⟨h,r₁,r₂,h₁,h₂,Eventually.of_forall hA⟩

/-- Every moment is absolutely integrable. -/
theorem moment (h : Annular f) (j : ℕ) : Integrable (fun ξ => (1 + ‖ξ‖) ^ j • f ξ) volume := by
  obtain ⟨r₁,r₂,-,-,hA⟩ := h.support
  exact Restart.Completed.Annular.annular_moment h.memLp hA j

theorem integrable (h : Annular f) : Integrable f volume := by simpa using h.moment 0

end Annular

namespace Profile

variable (P : Profile) (f : Domain 3 → ℂ)

/-- The low piece `f_lo = φ(|ξ|) f`. -/
def lowPiece (ξ : Domain 3) : ℂ := (P.low ‖ξ‖ : ℂ) * f ξ

/-- The band piece `f_p = ψ(2^{-p}|ξ|) f`. Every integer labels a homogeneous band. -/
def piece (p : ℤ) (ξ : Domain 3) : ℂ := (P.scaled p ‖ξ‖ : ℂ) * f ξ

theorem low_multiplier : Continuous fun ξ : Domain 3 => (P.low ‖ξ‖ : ℂ) :=
  Complex.continuous_ofReal.comp (P.low_smooth.continuous.comp continuous_norm)

theorem scaled_multiplier (p : ℤ) : Continuous fun ξ : Domain 3 => (P.scaled p ‖ξ‖ : ℂ) :=
  Complex.continuous_ofReal.comp (P.band_smooth.continuous.comp
    (continuous_const.mul continuous_norm))

theorem scaled_norm (p : ℤ) (r : ℝ) : ‖(P.scaled p r : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (P.scaled_range p r).1]
  exact (P.scaled_range p r).2

theorem low_norm (r : ℝ) : ‖(P.low r : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (P.low_range r).1]
  exact (P.low_range r).2

variable {f}

theorem piece_zero {p : ℤ} {ξ : Domain 3} (h : ‖ξ‖ ∉ Icc ((2:ℝ) ^ (p-1)) (2 ^ (p+1))) :
    P.piece f p ξ = 0 := by
  rw [piece,P.scaled_zero h,Complex.ofReal_zero,zero_mul]

theorem lowPiece_zero {ξ : Domain 3} (h : 1 ≤ ‖ξ‖) : P.lowPiece f ξ = 0 := by
  rw [lowPiece,P.low_zero h,Complex.ofReal_zero,zero_mul]

/-- The band piece of any function is annular as soon as it is square integrable. -/
theorem piece_annular {p : ℤ} (h : MemLp (P.piece f p) 2 volume) : Annular (P.piece f p) :=
  .of_memLp h (zpow_pos two_pos _) (zpow_lt_zpow_right₀ one_lt_two (by omega)) fun _ h =>
    P.piece_zero h

theorem _root_.Curvature.Strichartz.Annular.piece (h : Annular f) (p : ℤ) :
    Annular (P.piece f p) :=
  h.mul (P.scaled_multiplier p).aestronglyMeasurable fun _ => P.scaled_norm p _

theorem _root_.Curvature.Strichartz.Annular.lowPiece (h : Annular f) : Annular (P.lowPiece f) :=
  h.mul P.low_multiplier.aestronglyMeasurable fun _ => P.low_norm _

section Integrals

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
    {u : X × Sphere → ℝ}

/-- The low block. -/
def lowWave (u : X × Sphere → ℝ) (f : Domain 3 → ℂ) : X → ℂ := waveIntegral u (P.lowPiece f)

/-- The band blocks. -/
def wave (u : X × Sphere → ℝ) (f : Domain 3 → ℂ) (p : ℤ) : X → ℂ := waveIntegral u (P.piece f p)

theorem _root_.Curvature.Strichartz.Annular.wave_smooth (h : Annular f)
    (hu : SmoothScalar (I.prod (𝓡 2)) u) : LocallyExtends I ∞ (waveIntegral u f) := by
  obtain ⟨r₁,r₂,h₁,-,hA⟩ := h.support
  exact waveIntegral_smooth hu h.memLp hA

/-- The blocks are smooth up to the time faces. -/
theorem blocks_smooth (hu : SmoothScalar (I.prod (𝓡 2)) u) (h : Annular f) :
    LocallyExtends I ∞ (P.lowWave u f) ∧ ∀ p, LocallyExtends I ∞ (P.wave u f p) :=
  ⟨(h.lowPiece P).wave_smooth hu,fun p => (h.piece P p).wave_smooth hu⟩

omit [TopologicalSpace X] in
/-- The blocks do not depend on the representative of the class. -/
theorem blocks_congr {f' : Domain 3 → ℂ} (h : f =ᵐ[volume] f') (u : X × Sphere → ℝ) :
    P.lowWave u f = P.lowWave u f' ∧ ∀ p, P.wave u f p = P.wave u f' p :=
  ⟨Restart.Completed.Annular.waveIntegral_congr (h.mono fun ξ hξ => by
      simp only [lowPiece,hξ]) u,
    fun p => Restart.Completed.Annular.waveIntegral_congr (h.mono fun ξ hξ => by
      simp only [piece,hξ]) u⟩

end Integrals

end Profile
end Curvature.Strichartz
