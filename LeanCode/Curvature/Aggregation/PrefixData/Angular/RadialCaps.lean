import Curvature.Aggregation.CapInputs.SingleCap
import Curvature.TransportCap.Frozen

/-!
# Radial representatives and polar integrals of the transport caps

For `st:fd147-3:rays`. The four radial transforms `F_a` of a cap are, at all angles and levels, the
transforms of the radial Plancherel lemma, for the input `h_a` with multiplier one and for the
original datum with the multiplier `(λ/Λ)^a`, with the value zero at the same bad angles. For a
Borel symbol with values in any tensor space, at a point where it is bounded in the angle, the cap
is the absolutely convergent integral against the weighted spectral datum. With the slots of the
symbol before the increment slots the same integral is obtained after the exchange of the two
blocks, which is an isometry.
-/

open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere σ)
open CapInputs (blockSwap)
open CapInputs.Point (amplitude)
open Initial.RadialPlancherel (Multiplier Positive profile φ_value)
open Optical.NormalData (Event)
open TransportCap (Cap Localizer SliceFrame Transport)

variable {S K : ℝ} {G : Transport S K} (b : Cap G)

/-- The multiplier `(λ/Λ)^a` on the half-line. -/
def powerMultiplier (Λ : ℝ) (a : ℤ) : Multiplier := fun r => (((r.val / Λ) ^ a : ℝ) : ℂ)

theorem powerMultiplier_measurable (Λ : ℝ) (a : ℤ) : Measurable (powerMultiplier Λ a) := by
  have h₁ : Measurable fun r : Positive => (r.val / Λ) ^ a := by
    rcases a with n | n
    · simpa only [Int.ofNat_eq_natCast,zpow_natCast] using
        (measurable_subtype_coe.div_const Λ).pow_const n
    · simp only [zpow_negSucc]
      exact ((measurable_subtype_coe.div_const Λ).pow_const (n + 1)).inv
  exact Complex.measurable_ofReal.comp h₁

/-- The radial Plancherel representative of the datum with the multiplier `(λ/Λ)^a` is the one of
`h_a` with multiplier one, including the angles where it is zero by convention. -/
theorem profile_power (a : ℤ) (θ : Sphere) (s : ℝ) :
    profile (powerMultiplier b.Λ a) b.h₀ θ s = Spectral.F (b.h a) s θ ∧
      (θ ∈ Initial.RadialPlancherel.Z (powerMultiplier b.Λ a) b.h₀ ↔
        θ ∈ Spectral.exceptional (b.h a)) := by
  have h₁ : ∀ r ∈ Ioi (0:ℝ), Initial.RadialPlancherel.φ (powerMultiplier b.Λ a) b.h₀ θ r =
      Initial.RadialPlancherel.φ 1 (b.h a) θ r := fun r hr => by
    have h₂ := φ_value (powerMultiplier_measurable b.Λ a) b.h₀ θ ⟨r,hr⟩
    have h₃ := φ_value (m := 1) measurable_const (b.h a) θ ⟨r,hr⟩
    refine h₂.trans (Eq.trans ?_ h₃.symm)
    rw [Pi.one_apply,one_mul]
    change (((r / b.Λ) ^ a : ℝ) : ℂ) * b.h₀ (r • θ.val) * _ =
      (((‖r • θ.val‖ / b.Λ) ^ a : ℝ) : ℂ) * b.h₀ (r • θ.val) * _
    rw [TransportCap.Datum.ray_norm θ hr]
  have h₂ : Initial.RadialPlancherel.mass (powerMultiplier b.Λ a) b.h₀ θ =
      Initial.RadialPlancherel.mass 1 (b.h a) θ :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [h₁ r hr]
  have h₃ : Initial.RadialPlancherel.energy (powerMultiplier b.Λ a) b.h₀ θ =
      Initial.RadialPlancherel.energy 1 (b.h a) θ :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [h₁ r hr]
  have h₄ : θ ∈ Initial.RadialPlancherel.Z (powerMultiplier b.Λ a) b.h₀ ↔
      θ ∈ Spectral.exceptional (b.h a) := by
    change (_ = ⊤ ∨ _ = ⊤) ↔ (_ = ⊤ ∨ _ = ⊤)
    rw [h₂,h₃]
  refine ⟨?_,h₄⟩
  by_cases h₅ : θ ∈ Spectral.exceptional (b.h a)
  · rw [Spectral.F_exceptional h₅,Initial.RadialPlancherel.profile_zero (h₄.mpr h₅)]
  · rw [Spectral.F,Initial.RadialPlancherel.profile_apply h₅,
      Initial.RadialPlancherel.profile_apply fun h => h₅ (h₄.mp h)]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => congrArg _ (h₁ r hr)

/-- The radial claims for one of the four inputs. The datum `h_a` is integrable and `λh_a` is square
integrable. At every angle the test of the cap in `λ²dλ` agrees with the one in `λ⁴dλ` and with the
tests of the radial Plancherel lemma. The transforms agree at every level and vanish at the bad
angles. -/
theorem cap_radial {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) :
    (Integrable (b.h a) ∧ MemLp (fun ξ => ‖ξ‖ • b.h a ξ) 2) ∧ ∀ θ : Sphere,
      (b.mass a θ < ⊤ ↔ ∫⁻ r in Ioi (0:ℝ),
        ENNReal.ofReal (r ^ 4) * ‖b.h a (r • (θ : Space))‖ₑ ^ 2 < ⊤) ∧
      (b.mass a θ < ⊤ ↔ θ ∉ Spectral.exceptional (b.h a)) ∧
      (∀ s, b.F a θ s = Spectral.F (b.h a) s θ ∧
        b.F a θ s = profile (powerMultiplier b.Λ a) b.h₀ θ s) ∧
      (¬ b.mass a θ < ⊤ → ∀ s, b.F a θ s = 0) := by
  refine ⟨CapInputs.spectral_integrable b.toDatum ha,fun θ =>
    ⟨CapInputs.radial_tests b.toDatum a θ,CapInputs.good_iff b.toDatum a θ,fun s => ?_,
      fun h s => congrFun (TransportCap.Datum.F_bad h) s⟩⟩
  have h := CapInputs.radial_eq b.toDatum a θ s
  exact ⟨h,h.trans (profile_power b a θ s).1.symm⟩

/-- Off one null set of angles all four transforms are the radial integrals, at every level. -/
theorem cap_levels : ∀ᵐ θ : Sphere ∂σ, ∀ a ∈ Icc (-2:ℤ) 1, ∀ s, b.F a θ s =
    ∫ r in Ioi (0:ℝ), Complex.exp (Complex.I * ↑(r * s)) * b.h a (r • (θ : Space)) *
      (r:ℂ) ^ 2 := by
  refine ae_all_iff.mpr fun a => ?_
  by_cases ha : a ∈ Icc (-2:ℤ) 1
  · filter_upwards [CapInputs.radial_integral b.toDatum ha] with θ hθ _ s
    exact hθ s
  · exact .of_forall fun θ h => absurd h ha

section Polar

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] (e : SliceFrame G.slab) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1)
    (k : ℕ)

include ha in
/-- The polar integral of a cap at a point where the symbol is bounded in the angle. It converges
absolutely, in `dξ` and in radial and angular variables. -/
theorem cap_polar {X : Event → Sphere → W} (hX : (b.capData.operator e).Borel X) {q : Event}
    (hq : q.1 ∈ Icc 0 S) {M : ℝ} (hM : ∀ θ ∈ b.cap, ‖X q θ‖ ≤ M) :
    Integrable (Spectral.integrand (fun θ => G.phase.phase θ q)
      (amplitude (b.capData.operator e) k X q) (b.h a)) ∧
    (b.capData.operator e).signed a k X q = Spectral.synthesis (fun θ => G.phase.phase θ q)
      (amplitude (b.capData.operator e) k X q) (b.h a) ∧
    (b.capData.operator e).signed a k X q = ∫ θ : Sphere, ∫ r in Ioi (0:ℝ),
      (Complex.exp (Complex.I * ↑(r * G.phase.phase θ q)) * b.h a (r • (θ : Space)) *
        (r:ℂ) ^ 2) • amplitude (b.capData.operator e) k X q θ ∂volume ∂σ := by
  have h₀ : 0 ≤ M := (norm_nonneg _).trans (hM b.ν b.center_mem)
  exact ⟨(CapInputs.Point.absolute (b.capData.operator e) (k := k) ⟨hq,mem_univ _⟩ ha hX hM h₀).1,
    CapInputs.Point.cap_eq (b.capData.operator e) (k := k) ⟨hq,mem_univ _⟩ ha hX hM h₀⟩

end Polar

section Exchange

variable {ι : Type*} [Fintype ι] (e : SliceFrame G.slab) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ)
    (X : Event → Sphere → PiLp 2 fun _ : ι => ℂ)

/-- The angular amplitude `η_ν (H ⊗ w^{⊗k})` with the slots of the symbol first. -/
def firstAmplitude (q : Event) (θ : Sphere) :
    PiLp 2 fun _ : ι => PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  (b.η θ : ℂ) • WithLp.toLp 2 fun i => WithLp.toLp 2 fun I : Fin k → Fin 3 =>
    X q θ i * ((∏ m, e.vector q (b.w q θ) (I m) : ℝ) : ℂ)

theorem firstAmplitude_eq (q : Event) (θ : Sphere) : firstAmplitude b e k X q θ =
    blockSwap (Fin k → Fin 3) ι ℂ (amplitude (b.capData.operator e) k X q θ) := by
  refine Eq.trans (congrArg (fun z => (b.η θ : ℂ) • z) ?_)
    (map_smul (blockSwap (Fin k → Fin 3) ι ℂ) _ _).symm
  ext i I
  exact mul_comm _ _

include ha in
/-- With the slots of the symbol first the cap is the same polar integral, up to the exchange of the
two blocks, which preserves the length. -/
theorem cap_exchange (hX : (b.capData.operator e).Borel X) {q : Event} (hq : q.1 ∈ Icc 0 S)
    {M : ℝ} (hM : ∀ θ ∈ b.cap, ‖X q θ‖ ≤ M) :
    blockSwap (Fin k → Fin 3) ι ℂ ((b.capData.operator e).signed a k X q) =
      Spectral.synthesis (fun θ => G.phase.phase θ q) (firstAmplitude b e k X q) (b.h a) ∧
    ‖Spectral.synthesis (fun θ => G.phase.phase θ q) (firstAmplitude b e k X q) (b.h a)‖ =
      ‖(b.capData.operator e).signed a k X q‖ := by
  let T := blockSwap (Fin k → Fin 3) ι ℂ
  have h₁ : T ((b.capData.operator e).signed a k X q) =
      Spectral.synthesis (fun θ => G.phase.phase θ q) (firstAmplitude b e k X q) (b.h a) := by
    refine (congrArg T (cap_polar b e ha k hX hq hM).2.1).trans ?_
    refine (T.toContinuousLinearEquiv.integral_comp_comm _).symm.trans ?_
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    change T (Spectral.integrand _ _ _ ξ) = Spectral.integrand _ _ _ ξ
    by_cases hξ : ξ = 0
    · rw [hξ,Spectral.integrand_origin,Spectral.integrand_origin,map_zero]
    · rw [Spectral.integrand_apply _ _ _ hξ,Spectral.integrand_apply _ _ _ hξ,
        firstAmplitude_eq,map_smul]
  exact ⟨h₁,h₁ ▸ T.norm_map _⟩

end Exchange

/-- The symbols `b^v f_r` are bounded in the angle at every point of the slab. -/
theorem weight_bounded {Ksh : ℝ} (m : Localizer Ksh) (v : ℤ) (r : ℕ) {q : Event}
    (hq : q.1 ∈ Icc 0 S) : ∃ M : ℝ, ∀ θ, ‖G.b q θ ^ v * G.symbol m r q θ‖ ≤ M := by
  have h₁ {F : Event → Sphere → ℝ} (hF : G.phase.JointFunction F) :
      Continuous fun θ : Sphere => F q θ :=
    continuousOn_univ.mp ((Optical.PhaseSlab.joint_continuousOn hF).comp
      (f := fun θ : Sphere => (q,θ)) (continuous_const.prodMk continuous_id).continuousOn
        fun θ _ => ⟨⟨hq,mem_univ _⟩,mem_univ θ⟩)
  have h₂ : Continuous fun θ : Sphere => G.b q θ := h₁ Optical.PhaseSlab.joint_b
  have h₃ : Continuous fun θ : Sphere => G.tau q θ := h₁ (TransportCap.joint_tau G.phase)
  have h₄ : Continuous fun θ : Sphere => G.b q θ ^ v * G.symbol m r q θ :=
    (h₂.zpow₀ v fun θ => .inl (G.b_pos hq θ).ne').mul
      ((continuous_const.mul h₃).mul ((h₂.sub continuous_const).pow r))
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h₄.continuousOn
  exact ⟨M,fun θ => hM θ (mem_univ θ)⟩

end Curvature.Aggregation.PrefixData
