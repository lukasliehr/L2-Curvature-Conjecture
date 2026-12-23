import Curvature.Aggregation.OrientedGram.AdjointIdentity
import Curvature.Aggregation.PreparedPair.Datum

/-!
# One separation test for both orders

Lemma `st:angular:pair-bounds`. The closed caps of radius `c_*/√Λ` of a prepared pair with the lower
chord bound of field (3) satisfy the hypotheses of `st:p1-adjoint:identity`. With `θ = |ν-ν'|` one
has `-q ≥ max (θ²/(8K_ch²)) ((r_*-2c_*)²/(2K_ch²Λ)) > 0`, `1-s² ≥ -q` and `g_t(U,N') = 0` on the
closed cap product, since `-q = |N-N'|²/2` and two directions of the caps have distance at least
`θ-2c_*/√Λ ≥ θ/2`. The weighted data `η_σh₀` are integrable with second norm at most `γ_σ`. Both
ordered identities, the cap fields and their pairing hold for the integrals `I` and `I_t` of the
pair. All expanded rows converge absolutely for the product with the two restricted Lebesgue
measures. The opposite order is the same lemma for the pair `d.swap`.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (pairDensity pairSection)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open OrientedGram
open Slab (side)
open Spectral (Datum angularMul annulus)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-! ### The hypotheses of the ordered identities -/

/-- The complex symbol of both slots. -/
def F (q : Event) (θ : Sphere) : ℂ := (d.f q θ : ℂ)

/-- The cap field `V_σ` of the prefix for the first or the second centre. -/
def capField (m : Fin 2) : Event → ℂ := d.X.V d.pair.j d.pair.r d.pair.h (d.pair.ν m)

theorem centre_mem (m : Fin 2) : d.pair.ν m ∈ (d.X.system d.pair.j).Γ :=
  ((d.X.system d.pair.j).mem_centres.mp (d.pair.cap m).mem).1

theorem annular_datum : Datum (annulus d.Λ) d.pair.h :=
  d.pair.datum.mono ((d.X.system d.pair.j).cell_subset _)

/-- The spectral datum `h₀` is integrable, since it is in `L²` and vanishes off the annulus. -/
theorem datum_integrable : Integrable d.pair.h MeasureTheory.volume :=
  d.annular_datum.integrable (Spectral.annulus_support d.sizes.1)

/-- The closed caps have the radius `c_*/√Λ`. -/
theorem mem_cap {m : Fin 2} {α : Sphere} :
    α ∈ d.cap m ↔ ‖α.val - (d.pair.ν m).val‖ ≤ C.caps.c / √d.Λ := by
  rw [cap,CapSystem.mem_B,(C.caps.δ_eq d.pair.j).1]
  rfl

theorem caps_eq : d.caps = capPairs d.Λ (C.caps.c / √d.Λ) (d.pair.ν 0) (d.pair.ν 1) := by
  have h (m : Fin 2) : d.pair.annularCap m = capAnnulus d.Λ (C.caps.c / √d.Λ) (d.pair.ν m) :=
    ext fun ξ => and_congr_right fun _ => d.mem_cap (m := m)
  rw [caps,h 0,h 1,capPairs]

theorem cap_weights : CapWeights d.Λ (C.caps.c / √d.Λ) (d.pair.ν 0) (d.pair.ν 1) (d.weight 0)
    (d.weight 1) d.pair.h where
  scale := d.sizes.1
  datum := d.annular_datum
  borel := (d.X.system d.pair.j).borel _ (d.centre_mem 0)
  borel' := (d.X.system d.pair.j).borel _ (d.centre_mem 1)
  range := (d.X.system d.pair.j).mem _ (d.centre_mem 0)
  range' := (d.X.system d.pair.j).mem _ (d.centre_mem 1)
  off _ h := (d.X.system d.pair.j).η_off (d.centre_mem 0) fun h' =>
    h.not_ge ((d.mem_cap (m := 0)).mp h')
  off' _ h := (d.X.system d.pair.j).η_off (d.centre_mem 1) fun h' =>
    h.not_ge ((d.mem_cap (m := 1)).mp h')

/-- The two caps of a prepared pair with the chord bound of field (3). -/
theorem ordered_caps : OrderedCaps d.phase d.Λ C.caps.c C.caps.r κ.K (d.pair.ν 0) (d.pair.ν 1)
    (d.weight 0) (d.weight 1) d.pair.h where
  one_le := one_le_pow₀ one_le_two
  pos := C.caps.c_mem.1
  aperture := by linarith [C.caps.c_mem.2,C.caps.one_le_r]
  one_le_K := κ.one_le_K
  separated := d.pair.separated.2
  chord q hq α hα β hβ := (d.field.single.chord d.pair.j d.pair.k _ d.pair.mem α
    (hα.imp (d.mem_cap (m := 0)).mpr (d.mem_cap (m := 1)).mpr) β
    (hβ.imp (d.mem_cap (m := 0)).mpr (d.mem_cap (m := 1)).mpr) q hq.1).1
  weights := d.cap_weights

/-- Lemma `st:p1-adjoint:identity` for the prepared pair. -/
theorem adjoints : NullAdjoints d.phase (fun q => C.χ₀ q.2) d.pair.r d.Λ C.caps.c C.caps.r κ.K
    (d.pair.ν 0) (d.pair.ν 1) (d.weight 0) (d.weight 1) d.pair.h :=
  d.ordered_caps.adjoints (χ₀ := fun q => C.χ₀ q.2) C.compact
    (C.smooth.comp contDiff_snd).contDiffOn
    (fun _ _ h => image_eq_zero_of_notMem_tsupport h) d.pair.r

/-- The cap fields of the prefix are those of `st:p1-adjoint:identity`. -/
theorem capField_eq (m : Fin 2) :
    d.capField m = nullField d.phase d.Λ d.f (d.weight m) d.pair.h := by
  funext q
  refine (d.X.V_apply d.annular_datum).trans (setIntegral_congr_fun
    (Spectral.annulus_support d.sizes.1).compact.measurableSet fun ξ _ => ?_)
  exact mul_assoc _ _ _

/-! ### The denominator on the closed cap product -/

/-- Two directions of the closed caps have distance at least `θ/2`. -/
theorem half_gap {α β : Sphere} (hα : α ∈ d.cap 0) (hβ : β ∈ d.cap 1) :
    d.gap / 2 ≤ ‖α.val - β.val‖ := by
  have h₀ : 0 < √d.Λ := Real.sqrt_pos.mpr d.sizes.1
  have h₁ := cap_distance (d.mem_cap.mp hα) (d.mem_cap.mp hβ)
  have h₂ : 4 * (C.caps.c / √d.Λ) ≤ d.gap := by
    rw [← mul_div_assoc,div_le_iff₀ h₀,mul_comm d.gap]
    exact (by linarith [C.caps.c_mem.2,C.caps.one_le_r] : 4 * C.caps.c ≤ C.caps.r).trans
      d.pair.separated.2
  change d.gap - 2 * (C.caps.c / √d.Λ) ≤ _ at h₁
  linarith

/-- `-q ≥ θ²/(8K_ch²)`, `1-s² ≥ -q` and `g_t(U,N') = 0` on the closed cap product. -/
theorem denominator {q : Event} (hq : q.1 ∈ Icc 0 d.S) {z : Space × Space} (hz : z ∈ d.caps) :
    d.gap ^ 2 / (8 * κ.K ^ 2) ≤ -Canonical.q d.phase q (unit z.1) (unit z.2) ∧
    -Canonical.q d.phase q (unit z.1) (unit z.2) ≤
      Canonical.sinSq d.phase q (unit z.1) (unit z.2) ∧
    d.X.datum.slab.slice q (Canonical.U d.phase q (unit z.1) (unit z.2)) (d.X.N q (unit z.2)) =
      0 := by
  have hK : 0 < κ.K := zero_lt_one.trans_le κ.one_le_K
  obtain ⟨-,-,⟨h₁,h₂⟩,h₃,h₄,-⟩ := d.across hq hz
  obtain ⟨h₅,h₆,-⟩ := Canonical.angle_scalars d.phase hq (mem_univ (unit z.1)) (mem_univ (unit z.2))
  have h₇ := (d.field.single.chord d.pair.j d.pair.k _ d.pair.mem _ (Or.inl h₁) _ (Or.inr h₂)
    q hq).1
  change κ.K⁻¹ * _ ≤ Canonical.gap d.phase q (unit z.1) (unit z.2) at h₇
  have h₈ : κ.K⁻¹ * (d.gap / 2) ≤ Canonical.gap d.phase q (unit z.1) (unit z.2) :=
    (mul_le_mul_of_nonneg_left (d.half_gap h₁ h₂) (inv_pos.mpr hK).le).trans h₇
  have h₉ : 0 ≤ κ.K⁻¹ * (d.gap / 2) :=
    mul_nonneg (inv_pos.mpr hK).le (half_pos d.spec.2.2.2.2.2.2.2.2.2.1).le
  refine ⟨?_,?_,(Canonical.angle_pairings d.phase hq (mem_univ _) (mem_univ _)).1⟩
  · have h := pow_le_pow_left₀ h₉ h₈ 2
    have h' : d.gap ^ 2 / (8 * κ.K ^ 2) = 1/2 * (κ.K⁻¹ * (d.gap / 2)) ^ 2 := by
      field_simp
      ring
    rw [h',h₅]
    linarith
  · rw [h₆]
    nlinarith

end PairDatum

end Curvature.Aggregation
