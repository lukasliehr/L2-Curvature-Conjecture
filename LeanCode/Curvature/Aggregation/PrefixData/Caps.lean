import Curvature.Aggregation.CapOperators
import Curvature.Aggregation.PrefixData.CapSystems
import Curvature.Angular.Assembled.Separation
import Curvature.Optical.Buffer.AngularCap

/-!
# Cap parameters of a selected prefix

Field (4) of `st:zp-s147:prefix-data`. The constant `K` bounds the chord, section and analytic cap
comparisons, and `A ≥ K` bounds the angular, slice, ray, transport and half-sector bases. The
aperture satisfies the three tests and the radius bounds of the estimates. One cap system is fixed
at every scale before the multipliers and the product. Angles in two caps that meet a common
macrocap have distance at most `d₀+4c_*/√Λ`, through the centres and a point of each cap in the
macrocap.
-/

open Metric Set
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)

/-- The radius of the caps is `c_*/√Λ` at `Λ = 2^j`, and it is at most `c_*`. -/
theorem CapConstants.δ_eq (κ : CapConstants) (j : ℕ) :
    κ.δ j = κ.c / √(2^j : ℝ) ∧ κ.δ j ≤ κ.c := by
  have h₁ : (2^j : ℝ) ^ (-(1:ℝ)/2) = (√(2^j : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg (by positivity)]
    norm_num
  refine ⟨by rw [CapConstants.δ,h₁,div_eq_mul_inv],mul_le_of_le_one_right κ.c_mem.1.le ?_⟩
  rw [h₁]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (one_le_pow₀ one_le_two))

namespace CapSystem

variable {κ : CapConstants} {j : ℕ} (K : CapSystem κ j)

/-- A centre and an angle of positive weight have distance at most `c_*/√Λ`. -/
theorem supported_le {ν ω : Sphere} (hν : ν ∈ K.Γ) (h : K.η ν ω ≠ 0) :
    ‖(ω : Space) - ν‖ ≤ κ.c / √(2^j : ℝ) := by
  rw [← (κ.δ_eq j).1]
  exact K.mem_B.mp (by_contra fun hn => h (K.η_off hν hn))

/-- If two caps meet a common macrocap, any two angles in their union have distance at most
`d₀+4c_*/√Λ`. -/
theorem macrocap_le {ν ν' : Sphere} {k : Fin κ.K₀} (hν : ν ∈ K.centres (K.Ω k))
    (hν' : ν' ∈ K.centres (K.Ω k)) {α α' : Sphere} (hα : α ∈ K.B ν ∪ K.B ν')
    (hα' : α' ∈ K.B ν ∪ K.B ν') : ‖(α : Space) - α'‖ ≤ κ.d₀ + 4 * (κ.c / √(2^j : ℝ)) := by
  have h {β : Sphere} (hβ : β ∈ K.B ν ∪ K.B ν') :
      ∃ z ∈ K.Ω k, ‖(β : Space) - z‖ ≤ 2 * κ.δ j := by
    obtain ⟨μ,hμ,hb⟩ : ∃ μ ∈ K.centres (K.Ω k), β ∈ K.B μ :=
      hβ.elim (fun h => ⟨ν,hν,h⟩) fun h => ⟨ν',hν',h⟩
    obtain ⟨z,hz,hzk⟩ := (K.mem_centres.mp hμ).2
    refine ⟨z,hzk,?_⟩
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (β : Space) μ z
    have h₂ := K.mem_B.mp hz
    rw [norm_sub_rev] at h₂
    linarith [K.mem_B.mp hb]
  obtain ⟨z,hz,h₁⟩ := h hα
  obtain ⟨z',hz',h₂⟩ := h hα'
  have h₃ := (K.macrocaps z).2 k z hz z' hz'
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (α : Space) z α'
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (z : Space) z' α'
  rw [norm_sub_rev] at h₂
  rw [← (κ.δ_eq j).1]
  linarith

end CapSystem

namespace PrefixData

/-- The numbers of the cap estimates that precede the cap parameters: the chord, section and
analytic comparisons, the bases of the angular, slice, ray, transport and half-sector estimates,
and the radius bounds of the angular estimates, the shear comparison and the cap separation. -/
structure CapBounds where
  chord : ℝ
  sect : ℝ
  analytic : ℝ
  angular : ℝ
  slice : ℝ
  ray : ℝ
  transport : ℝ
  half : ℝ
  cAngular : ℝ
  cShear : ℝ
  cSeparation : ℝ
  radius_pos : 0 < cAngular ∧ 0 < cShear ∧ 0 < cSeparation

/-- The largest of the three comparisons. -/
def CapBounds.comparison (b : CapBounds) : ℝ := max b.chord (max b.sect b.analytic)

/-- The largest of the five bases. -/
def CapBounds.base (b : CapBounds) : ℝ :=
  max b.angular (max b.slice (max b.ray (max b.transport b.half)))

/-- The smallest of the three radius bounds. -/
def CapBounds.radius (b : CapBounds) : ℝ := min b.cAngular (min b.cShear b.cSeparation)

theorem CapBounds.radius_pos' (b : CapBounds) : 0 < b.radius :=
  lt_min b.radius_pos.1 (lt_min b.radius_pos.2.1 b.radius_pos.2.2)

/-- The cap parameters of field (4) and one cap system at every scale `Λ = 2^j`. -/
structure CapParameters (b : CapBounds) where
  K : ℝ
  A : ℝ
  one_le_K : 1 ≤ K
  K_le_A : K ≤ A
  comparisons : b.comparison ≤ K
  bases : b.base ≤ A
  /-- The constants `c_*,c₀,r_*,d₀` and the macrocap count. -/
  caps : CapConstants
  radius : caps.c ≤ b.radius
  aperture : caps.c ≤ (128 * K^2)⁻¹
  margin : 12 * max 1 (max A K) * caps.c / caps.r ≤ (100 * K^3)⁻¹
  diameter : K * (caps.d₀ + 4 * caps.c) ≤ 1
  system : ∀ j, CapSystem caps j

/-- The lapse powers `-3,…,3` of the cut and ray inputs. -/
def lapsePowers : Finset ℤ := Finset.Icc (-3) 3

/-- The weight of degree four in the separated series. -/
def seriesWeight (l : ℕ) : ℝ := (1 + l) ^ 4

/-- The weights of the separated series are bounded after a factor `2^{-l}`. -/
theorem seriesWeight_le (l : ℕ) : 0 < seriesWeight l ∧
    (2:ℝ)⁻¹ ^ l * seriesWeight l ≤ Angular.Assembled.degreeWeight :=
  ⟨by unfold seriesWeight; positivity,Angular.Assembled.degree_le l⟩

namespace CapParameters

variable {b : CapBounds} (P : CapParameters b)

/-- The ranges `r_* ≥ 1`, `0 < c_* ≤ 1/8`, `0 < d₀ ≤ 1/4`, `c₀ ∈ (0,1]` and the macrocap count. -/
theorem ranges : 1 ≤ P.caps.r ∧ P.caps.c ∈ Ioc (0:ℝ) (1/8) ∧ P.caps.d₀ ∈ Ioc (0:ℝ) (1/4) ∧
    P.caps.c₀ ∈ Ioc (0:ℝ) 1 ∧ 1 ≤ P.caps.K₀ :=
  ⟨P.caps.one_le_r,P.caps.c_mem,P.caps.d₀_mem,P.caps.c₀_mem,P.caps.one_le_K₀⟩

/-- `K` bounds each comparison, `A` bounds each base and `K`, and `c_*` is within each radius
bound. -/
theorem bounds : (b.chord ≤ P.K ∧ b.sect ≤ P.K ∧ b.analytic ≤ P.K) ∧
    (b.angular ≤ P.A ∧ b.slice ≤ P.A ∧ b.ray ≤ P.A ∧ b.transport ≤ P.A ∧ b.half ≤ P.A) ∧
    P.caps.c ≤ b.cAngular ∧ P.caps.c ≤ b.cShear ∧ P.caps.c ≤ b.cSeparation := by
  obtain ⟨h₁,h₂,h₃⟩ := (max_le_iff.mp P.comparisons).imp_right max_le_iff.mp
  obtain ⟨h₄,h⟩ := max_le_iff.mp P.bases
  obtain ⟨h₅,h⟩ := max_le_iff.mp h
  obtain ⟨h₆,h⟩ := max_le_iff.mp h
  obtain ⟨h₇,h₈⟩ := max_le_iff.mp h
  obtain ⟨h₉,h⟩ := le_min_iff.mp P.radius
  exact ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆,h₇,h₈⟩,h₉,le_min_iff.mp h⟩

/-- The second test in the form of the degree margin of the separated coefficients. -/
theorem degree_margin :
    6 * (2 * max 1 (max P.A P.K)) * P.caps.c / P.caps.r ≤ (100 * P.K^3)⁻¹ :=
  (by ring : 6 * (2 * max 1 (max P.A P.K)) * P.caps.c / P.caps.r =
    12 * max 1 (max P.A P.K) * P.caps.c / P.caps.r).trans_le P.margin

/-- The caps have radius `c_*/√Λ`. Supported angles have this distance from their centre. If two
caps meet a common macrocap, two angles in their union have distance at most `d₀+4c_*/√Λ`, and this
distance times `K` is at most one. -/
theorem distances (j : ℕ) : P.caps.δ j = P.caps.c / √(2^j : ℝ) ∧
    (∀ ν ∈ (P.system j).Γ, ∀ ω, (P.system j).η ν ω ≠ 0 →
      ‖(ω : Space) - ν‖ ≤ P.caps.c / √(2^j : ℝ)) ∧
    ∀ k, ∀ ν ∈ (P.system j).centres ((P.system j).Ω k),
      ∀ ν' ∈ (P.system j).centres ((P.system j).Ω k),
      ∀ α ∈ (P.system j).B ν ∪ (P.system j).B ν', ∀ α' ∈ (P.system j).B ν ∪ (P.system j).B ν',
        ‖(α : Space) - α'‖ ≤ P.caps.d₀ + 4 * (P.caps.c / √(2^j : ℝ)) ∧
          P.K * ‖(α : Space) - α'‖ ≤ 1 := by
  refine ⟨(P.caps.δ_eq j).1,fun ν hν ω h => (P.system j).supported_le hν h,
    fun k ν hν ν' hν' α hα α' hα' => ?_⟩
  have h := (P.system j).macrocap_le hν hν' hα hα'
  have hc := (P.caps.δ_eq j).1 ▸ (P.caps.δ_eq j).2
  refine ⟨h,le_trans ?_ P.diameter⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans P.one_le_K)

/-- The weights are Borel with sum one, the macrocaps are a Borel partition, and the scaled
separation of a centre from itself is zero. -/
theorem weights (j : ℕ) : (∀ ν ∈ (P.system j).Γ, Measurable ((P.system j).η ν) ∧
      ∀ ω, (P.system j).η ν ω ∈ Icc (0:ℝ) 1) ∧
    (∀ ω, ∑ ν ∈ (P.system j).Γ, (P.system j).η ν ω = 1) ∧
    (∀ k, MeasurableSet ((P.system j).Ω k) ∧ diam ((P.system j).Ω k) ≤ P.caps.d₀) ∧
    (∀ ω, ∃! k, ω ∈ (P.system j).Ω k) ∧ ∀ ν, (P.system j).r ν ν = 0 :=
  ⟨fun ν hν => ⟨(P.system j).borel ν hν,(P.system j).mem ν hν⟩,(P.system j).sum,
    fun k => ⟨(P.system j).Ω_borel k,(P.system j).Ω_diam k⟩,
    fun ω => ((P.system j).macrocaps ω).1,(P.system j).r_self⟩

/-- The angular choices of the prepared buffers, with the powers `-3,…,3`. -/
def toBuffer : Optical.Buffer.CapChoices where
  powers := lapsePowers.image (Int.cast : ℤ → ℝ)
  zero_mem := Finset.mem_image.mpr ⟨0,by decide,Int.cast_zero⟩
  neg_one_mem := Finset.mem_image.mpr ⟨-1,by decide,by norm_num⟩
  r := P.caps.r
  one_le_r := P.caps.one_le_r
  d₀ := P.caps.d₀
  d₀_mem := P.caps.d₀_mem

end CapParameters

/-- Cap parameters exist for every `K` and `A` above the given bounds, every `r_* ≥ 1` and every
separation factor. The diameter bound can be `1/(4K)`. -/
theorem exists_capParameters (b : CapBounds) {K A r c₀ : ℝ} (hK : 1 ≤ K) (hb : b.comparison ≤ K)
    (hA : K ≤ A) (hb' : b.base ≤ A) (hr : 1 ≤ r) (hc₀ : c₀ ∈ Ioc (0:ℝ) 1) :
    ∃ P : CapParameters b, P.K = K ∧ P.A = A ∧ P.caps.r = r ∧ P.caps.c₀ = c₀ ∧
      P.caps.d₀ = 1 / (4*K) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let m := max 1 (max A K)
  have hm : 0 < m := lt_max_of_lt_left one_pos
  let c := min (min (1/8) b.radius) (min (min (128*K^2)⁻¹ (3/(16*K))) ((100*K^3)⁻¹ * r / (12*m)))
  have hc : 0 < c := lt_min (lt_min (by norm_num) b.radius_pos') (lt_min (lt_min (by positivity)
    (by positivity)) (by positivity))
  have h₁ : c ≤ 1/8 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : c ≤ b.radius := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : c ≤ (128*K^2)⁻¹ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₄ : c ≤ 3/(16*K) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₅ : c ≤ (100*K^3)⁻¹ * r / (12*m) := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 1 / (4*K) ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  obtain ⟨κ,e₁,e₂,e₃,e₄,hs⟩ := exists_capConstants ⟨hc,h₁⟩ hc₀ hr hd
  refine ⟨⟨K,A,hK,hA,hb,hb',κ,e₁ ▸ h₂,e₁ ▸ h₃,?_,?_,fun j => (hs j).some⟩,rfl,rfl,e₃,e₂,e₄⟩
  · rw [e₁,e₃,div_le_iff₀ hr₀]
    calc 12 * m * c ≤ 12 * m * ((100*K^3)⁻¹ * r / (12*m)) := by gcongr
      _ = (100*K^3)⁻¹ * r := by field_simp
  · rw [e₁,e₄]
    calc K * (1/(4*K) + 4*c) ≤ K * (1/(4*K) + 4*(3/(16*K))) := by gcongr
      _ = 1 := by field_simp; norm_num

end PrefixData
end Curvature.Aggregation
