import Curvature.Aggregation.SpectralPoint
import Mathlib.Data.Int.Log

/-!
# Caps and macrocaps

Definition `st:aggregation:caps`. The constants `c_*,c₀,r_*,d₀,K₀` are fixed first. A cap system at
the scale `Λ = 2^j` consists of a finite set of centres with a Borel partition of unity subordinate
to the closed chordal caps of radius `δ = c_*Λ^{-1/2}`, whose centres are `c₀δ`-separated, and a
finite partition of the sphere into Borel macrocaps of diameter at most `d₀`. The weight of a centre
acts on a spectral datum through its angle, and the mass `γ_ν(h)` is the norm of `η_ν^{1/2}h`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere σ)
open Coarea.Polar (radial weight polar_nonneg)
open Initial.Differentiate (unit unit_apply unit_measurable)
open TransportCap.Datum (ray_norm unit_ray)
open Spectral

/-! ### Angular multiplication -/

namespace Spectral

/-- The product `(φh)(λω) = φ(ω)h(λω)` of a datum with a function of the angle. -/
def angularMul (φ : Sphere → ℝ) (h : Space → ℂ) (ξ : Space) : ℂ := (φ (unit ξ) : ℂ) * h ξ

theorem angularMul_ray (φ : Sphere → ℝ) (h : Space → ℂ) (ω : Sphere) {r : ℝ} (hr : 0 < r) :
    angularMul φ h (r • (ω : Space)) = (φ ω : ℂ) * h (r • (ω : Space)) := by
  rw [angularMul,unit_ray ω hr]

variable {Q : Set Space} {h g : Space → ℂ} {φ : Sphere → ℝ} {C : ℝ}

theorem Datum.angularMul (d : Datum Q h) (hφ : Measurable φ) (hC : ∀ ω, |φ ω| ≤ C) :
    Datum Q (angularMul φ h) ∧
      eLpNorm (Spectral.angularMul φ h) 2 volume ≤ ENNReal.ofReal C * eLpNorm h 2 volume :=
  d.mul (Complex.measurable_ofReal.comp (hφ.comp unit_measurable)) fun ξ _ => by
    rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs]
    exact hC (unit ξ)

theorem angularMul_congr (φ : Sphere → ℝ) (he : h =ᵐ[volume] g) :
    angularMul φ h =ᵐ[volume] angularMul φ g := by
  filter_upwards [he] with ξ hξ
  rw [angularMul,angularMul,hξ]

/-- An angular weight can be moved from the datum to the amplitude. -/
theorem synthesis_angular_weight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ψ : Sphere → ℝ) (a : Sphere → V) (φ : Sphere → ℝ) (h : Space → ℂ) :
    synthesis ψ a (angularMul φ h) = synthesis ψ (fun ω => (φ ω : ℂ) • a ω) h := by
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin]
  · simp only [integrand_apply _ _ _ hξ,angularMul,smul_smul]
    congr 1
    ring

end Spectral

/-! ### Constants and cap systems -/

/-- The fixed constants `0 < c_* ≤ 1/8`, `0 < c₀ ≤ 1`, `r_* ≥ 1`, `0 < d₀ ≤ 1/4` and `K₀ ≥ 1`. -/
structure CapConstants where
  c : ℝ
  c₀ : ℝ
  r : ℝ
  d₀ : ℝ
  K₀ : ℕ
  c_mem : c ∈ Ioc (0:ℝ) (1/8)
  c₀_mem : c₀ ∈ Ioc (0:ℝ) 1
  one_le_r : 1 ≤ r
  d₀_mem : d₀ ∈ Ioc (0:ℝ) (1/4)
  one_le_K₀ : 1 ≤ K₀

namespace CapConstants

variable (κ : CapConstants)

/-- The chord radius `δ = c_*Λ^{-1/2}` at `Λ = 2^j`. -/
def δ (j : ℕ) : ℝ := κ.c * (2^j : ℝ) ^ (-(1:ℝ)/2)

theorem δ_mem (j : ℕ) : κ.δ j ∈ Ioc (0:ℝ) (1/8) := by
  have h1 : (0:ℝ) < (2^j : ℝ) ^ (-(1:ℝ)/2) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : (2^j : ℝ) ^ (-(1:ℝ)/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two) (by norm_num)
  exact ⟨mul_pos κ.c_mem.1 h1,(mul_le_of_le_one_right κ.c_mem.1.le h2).trans κ.c_mem.2⟩

end CapConstants

/-- The number `l₀ = ⌊j/2⌋`. -/
def halfScale (j : ℕ) : ℕ := j / 2

/-- A cap system for the constants `κ` at the scale `Λ = 2^j`, (K1) and (K3). The closed ball of the
sphere is taken for the chordal distance of `ℝ³`. -/
structure CapSystem (κ : CapConstants) (j : ℕ) where
  Γ : Finset Sphere
  η : Sphere → Sphere → ℝ
  borel : ∀ ν ∈ Γ, Measurable (η ν)
  mem : ∀ ν ∈ Γ, ∀ ω, η ν ω ∈ Icc (0:ℝ) 1
  sum : ∀ ω, ∑ ν ∈ Γ, η ν ω = 1
  support : ∀ ν ∈ Γ, tsupport (η ν) ⊆ closedBall ν (κ.δ j)
  separated : ∀ ν ∈ Γ, ∀ ν' ∈ Γ, ν ≠ ν' → κ.c₀ * κ.δ j ≤ dist ν ν'
  Ω : Fin κ.K₀ → Set Sphere
  Ω_borel : ∀ k, MeasurableSet (Ω k)
  Ω_disjoint : Pairwise (Function.onFun Disjoint Ω)
  Ω_cover : ⋃ k, Ω k = univ
  Ω_diam : ∀ k, diam (Ω k) ≤ κ.d₀

namespace CapSystem

variable {κ : CapConstants} {j : ℕ} (K : CapSystem κ j)

/-- The cap `B_ν = {ω : |ω - ν| ≤ δ}`. -/
def B (_ : CapSystem κ j) (ν : Sphere) : Set Sphere := closedBall ν (κ.δ j)

theorem mem_B {ν ω : Sphere} : ω ∈ K.B ν ↔ ‖(ω : Space) - ν‖ ≤ κ.δ j := by
  rw [B,mem_closedBall,Subtype.dist_eq,dist_eq_norm]

theorem η_off {ν : Sphere} (hν : ν ∈ K.Γ) {ω : Sphere} (hω : ω ∉ K.B ν) : K.η ν ω = 0 :=
  Function.notMem_support.mp fun h => hω (K.support ν hν (subset_tsupport _ h))

theorem η_abs {ν : Sphere} (hν : ν ∈ K.Γ) (ω : Sphere) : |K.η ν ω| ≤ 1 := by
  rw [abs_of_nonneg (K.mem ν hν ω).1]
  exact (K.mem ν hν ω).2

/-- The set of centres is not empty, and every angle lies in the cap of some centre. -/
theorem exists_centre (ω : Sphere) : ∃ ν ∈ K.Γ, ω ∈ K.B ν := by
  by_contra! h
  have h1 := K.sum ω
  rw [Finset.sum_eq_zero fun ν hν => K.η_off hν (h ν hν)] at h1
  exact zero_ne_one h1

/-! ### Pairs of centres -/

/-- The separation `ϑ_{νν'} = |ν - ν'|`. -/
def ϑ (_ : CapSystem κ j) (ν ν' : Sphere) : ℝ := ‖(ν : Space) - ν'‖

/-- The scaled separation `r_{νν'} = Λ^{1/2}ϑ_{νν'}`. -/
def r (ν ν' : Sphere) : ℝ := (2^j : ℝ) ^ ((1:ℝ)/2) * K.ϑ ν ν'

/-- The integer `M_{νν'}` with `2^M ≤ Λϑ_{νν'} < 2^{M+1}`. -/
def M (ν ν' : Sphere) : ℤ := Int.log 2 ((2^j : ℝ) * K.ϑ ν ν')

/-- A distinct pair of centres with `r_{νν'} < r_*`. -/
def Neighbouring (ν ν' : Sphere) : Prop := ν ≠ ν' ∧ K.r ν ν' < κ.r

/-- A distinct pair of centres with `r_{νν'} ≥ r_*`. -/
def Separated (ν ν' : Sphere) : Prop := ν ≠ ν' ∧ κ.r ≤ K.r ν ν'

theorem ϑ_dist (ν ν' : Sphere) : K.ϑ ν ν' = dist ν ν' := by
  rw [ϑ,Subtype.dist_eq,dist_eq_norm]

theorem ϑ_pos {ν ν' : Sphere} (h : ν ≠ ν') : 0 < K.ϑ ν ν' := by
  rw [ϑ_dist]
  exact dist_pos.mpr h

theorem ϑ_symm (ν ν' : Sphere) : K.ϑ ν ν' = K.ϑ ν' ν := by
  rw [ϑ_dist,ϑ_dist,dist_comm]

theorem r_self (ν : Sphere) : K.r ν ν = 0 := by rw [r,ϑ,sub_self,norm_zero,mul_zero]

theorem r_symm (ν ν' : Sphere) : K.r ν ν' = K.r ν' ν := by rw [r,r,ϑ_symm]

/-- The integer `M_{νν'}` is determined by its defining property. -/
theorem M_spec {ν ν' : Sphere} (h : ν ≠ ν') (m : ℤ) : m = K.M ν ν' ↔
    (2:ℝ) ^ m ≤ (2^j : ℝ) * K.ϑ ν ν' ∧ (2^j : ℝ) * K.ϑ ν ν' < (2:ℝ) ^ (m + 1) := by
  have h0 : (0:ℝ) < (2^j : ℝ) * K.ϑ ν ν' := mul_pos (by positivity) (K.ϑ_pos h)
  have h1 : ((2:ℕ) : ℝ) ^ K.M ν ν' ≤ (2^j : ℝ) * K.ϑ ν ν' := Int.zpow_log_le_self one_lt_two h0
  have h2 : (2^j : ℝ) * K.ϑ ν ν' < ((2:ℕ) : ℝ) ^ (K.M ν ν' + 1) :=
    Int.lt_zpow_succ_log_self one_lt_two _
  rw [Nat.cast_ofNat] at h1 h2
  constructor
  · rintro rfl
    exact ⟨h1,h2⟩
  · rintro ⟨h3,h4⟩
    have h5 := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).mp (h3.trans_lt h2)
    have h6 := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).mp (h1.trans_lt h4)
    omega

/-- A distinct pair is either neighbouring or separated. -/
theorem pair_cases {ν ν' : Sphere} (h : ν ≠ ν') :
    (K.Neighbouring ν ν' ∨ K.Separated ν ν') ∧ ¬(K.Neighbouring ν ν' ∧ K.Separated ν ν') :=
  ⟨(lt_or_ge (K.r ν ν') κ.r).imp (⟨h,·⟩) (⟨h,·⟩),fun h1 => h1.1.2.not_ge h1.2.2⟩

/-! ### Macrocaps -/

open Classical in
/-- The centres `Γ(Ω) = {ν ∈ Γ : B_ν ∩ Ω ≠ ∅}`. -/
def centres (Ω : Set Sphere) : Finset Sphere := K.Γ.filter fun ν => (K.B ν ∩ Ω).Nonempty

theorem mem_centres {Ω : Set Sphere} {ν : Sphere} :
    ν ∈ K.centres Ω ↔ ν ∈ K.Γ ∧ (K.B ν ∩ Ω).Nonempty := by
  classical
  exact Finset.mem_filter

/-- Every angle lies in exactly one macrocap, and two angles of a macrocap have distance at most
`d₀`. -/
theorem macrocaps (ω : Sphere) : (∃! k, ω ∈ K.Ω k) ∧
    ∀ k, ∀ ω₁ ∈ K.Ω k, ∀ ω₂ ∈ K.Ω k, ‖(ω₁ : Space) - ω₂‖ ≤ κ.d₀ := by
  refine ⟨?_,fun k ω₁ h1 ω₂ h2 => ?_⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.mp ((K.Ω_cover.symm ▸ mem_univ ω : ω ∈ ⋃ k, K.Ω k))
    refine ⟨k,hk,fun k' hk' => ?_⟩
    by_contra hne
    exact (Set.disjoint_left.mp (K.Ω_disjoint hne) hk') hk
  · rw [← dist_eq_norm,← Subtype.dist_eq]
    exact (dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) h1 h2).trans
      (K.Ω_diam k)

end CapSystem

end Curvature.Aggregation
