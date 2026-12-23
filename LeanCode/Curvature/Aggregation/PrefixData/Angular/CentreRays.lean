import Curvature.Aggregation.PrefixData.Angular.FirstOrder
import Curvature.Aggregation.PrefixData.Angular.RadialCaps
import Curvature.Aggregation.PrefixData.Angular.RayInputs
import Curvature.Aggregation.PrefixData.Angular.Rows
import Curvature.Aggregation.PrefixData.Angular.Sections
import Curvature.Aggregation.PrefixData.Angular.Split
import Curvature.Aggregation.PrefixHeat.CutHeat

/-!
# Full amplitudes on the centre rays

**Lemma** `st:fd147-3:rays` with the angular records as a hypothesis. The parameters of `D₁` before
the caps determine numbers `H ≥ 2` and `K_sh ≥ 1` and a size threshold. For all smaller data the
individual estimates, the pointwise ray suprema and the face bounds of `f_p`, `d_Pf_p`, `Lf_p` hold
at `H`. Every `K ≥ H` is the constant of a signed prefix. On each of its caps with the given
aperture and any Borel annular datum the caps with the symbols `1` and `b^v f_p`, `v = -4,…,3`, have
the bulk, centre and slice bounds with `4C_full(Kc_*)^k(1+k)²`, `C_full = √K C_a`, and the whole
transport record holds with the given Borel split. The radial and polar claims for the caps are in
`RadialCaps`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional
open TransportCap (Cap Localizer Transport)

/-- The estimates with a Borel annular datum on one cap, with the prefactor `C_full = √K C_a`, and
the transport record of the cap with the base `A₀` and the prefactor `C₀`. -/
structure CapRecord {S K Ksh : ℝ} {G : Transport S K} (b : Cap G) (m : Localizer Ksh)
    (X Y : Event → Sphere → Tensor Space 0 2) (Ca A₀ C₀ : ℝ) : Prop where
  one : AmplitudeBounds b (fun _ _ => 1) 1 (√K * Ca)
  weight : ∀ v ∈ Icc (-4:ℤ) 3, ∀ r, AmplitudeBounds b
    (fun q θ => G.b q θ ^ v * G.symbol m r q θ) (m.ε * (1/64) ^ r) (√K * Ca)
  physical : b.Physical m X Y A₀ C₀

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The estimates on a signed prefix formed from X, before the choice of a cap. -/
structure FaceRecord {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)
    {C' : PrefixChoices p} (Z : SignedPrefix C' X.S X.record.q.η) (H : ℝ) : Prop where
  /-- The face data with the comparisons of the labels, the graphs and the areas. -/
  face : Z.FaceInput H (3/2)
  regular : Z.CutRegular
  /-- The sum of the lengths of `χ,d,κ̄,ζ` in `L²(dt)` on every transported ray. -/
  rays : ∀ (θ : Sphere) (z : ℝ × TransportCap.Plane),
    raySum X.T minus θ X.S (fun t => (Z.charts.chart θ).x t z) ≤
      ENNReal.ofReal (H * X.record.q.η)
  /-- Every cap datum of a dyadic frequency gives a cap of the prefix, by the chord bound. -/
  caps : ∀ (E : TransportCap.Datum) (j : ℕ), E.Λ = 2 ^ j →
    ∃ b : Cap Z.transport, b.toDatum = E ∧ b.j = j
  /-- `|f_r| ≤ H e_r` at every point of every face. -/
  value : ∀ (r : ℕ) (v : ℝ) (θ : Sphere), ∀ q ∈ Z.sheet v θ, |Z.f r q θ| ≤ H * Z.e r
  /-- `𝖲(d_Pf_r) + ‖Lf_r‖₂ ≤ H e_r` on every face. -/
  source : ∀ (r : ℕ) (v : ℝ) (θ : Sphere),
    (Z.charts.chart θ).faceR v (fun q => Z.phase.size q θ
      (one (Z.phase.gradP θ (fun q => Z.f r q θ) q))) +
        eLpNorm (fun q => Z.symbolRate r q θ) 2 (Z.faceMeasure v θ) ≤ ENNReal.ofReal (H * Z.e r)

/-- The conclusions of `st:fd147-3:rays` on one datum of `D₁`, with the numbers H and `K_sh`. -/
structure RayEstimates {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) (D : Domain C.toDomainChoices X) (κ : IndividualCaps C)
    {H Ksh : ℝ} (h₂ : 2 ≤ H) (hs : 1 ≤ Ksh) (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) : Prop where
  /-- The face and chart comparisons, the five lapse and coefficient norms, row (1), the section
  bounds and the Borel split. -/
  individual : IndividualEstimates X D κ (one_le_two.trans h₂) Ksh
  /-- The sum of the four pointwise ray suprema on each face. -/
  row : ∀ (θ : Sphere) (v : ℝ), rayRow X.T minus θ v X.S ≤ ENNReal.ofReal (H * X.record.q.η)
  /-- The shear split of the angular estimates. -/
  shear : ∃ U W, (D.uniform.buffer minus).ShearBounds C.χ₀ U X.record.q.η C.tests.shear W
  /-- The estimates on the caps for every `K ≥ H`. The constants `C_a,A₀,C₀` follow K. All caps of
  the aperture and one shear split of the slab are allowed. -/
  signed : ∀ {K : ℝ} (hK : 1 ≤ K), H ≤ K → ∀ σ : Sign,
    ∃ Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η,
      X.IsSigned D.labels.toLabelCharts hK κ.system σ Z ∧ FaceRecord X Z H ∧
      ∀ {Ca A₀ C₀ : ℝ}, max 1 (max C.tests.fixed C.tests.ray) ≤ Ca → K ≤ A₀ →
        4 * max 1 (√K * Ca) ≤ C₀ → ∀ U W,
          (D.uniform.buffer minus).ShearBounds C.χ₀ U X.record.q.η C.tests.shear W →
            ∀ b : Cap Z.transport, b.c = κ.caps.c → CapRecord b (Z.localizerAt hs hχ)
              (fun q θ => slots ((D.uniform.buffer minus).innerShear C.χ₀ U q θ))
              (fun q θ => slots ((D.uniform.buffer minus).restShear C.χ₀ U q θ)) Ca A₀ C₀

/-- The coordinate derivative of the cutoff is bounded. -/
theorem BaseChoices.exists_slope (C : BaseChoices p) : ∃ B : ℝ, ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ B := by
  have h₁ : HasCompactSupport C.χ₀ := by
    refine (isCompact_closedBall (0 : Space) (2 * C.R)).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (C.cutoffs_spec.2.2.2.2.1 x (not_le.mp h).le)
  exact (h₁.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (C.cutoffs_spec.1.1.continuous_fderiv (by simp))

namespace Base.IsSigned

variable {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}
    {K : ℝ} {hK : 1 ≤ K} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η}
    (hZ : X.IsSigned D.labels.toLabelCharts hK κ.system σ Z)
include hZ

/-- Every cap datum of a dyadic frequency gives a cap of the signed prefix. -/
theorem exists_cap {H₁ : ℝ} (R : PrefixRows H₁ X D) (h₂ : 2 ≤ K) (E : TransportCap.Datum) {j : ℕ}
    (hE : E.Λ = 2 ^ j) : ∃ b : Cap Z.transport, b.toDatum = E ∧ b.j = j := by
  refine ⟨⟨E,j,hE,fun q hq θ _ => ?_⟩,rfl,rfl⟩
  rw [hZ.normal_eq hq θ,hZ.normal_eq hq E.ν]
  exact (hZ.same.slab.length hq _).trans_le ((R.chord q hq θ E.ν).2.trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))

/-- The estimates before the choice of a cap, from the face data and the displays of the compact
scalar. -/
theorem faceRecord {H₁ Kf a H : ℝ} (R : PrefixRows H₁ X D) (hF : Z.FaceInput Kf (3/2))
    (hE : Z.CutEstimates a) (hr : Z.CutRegular) (hK₂ : 2 ≤ K) (h₁ : H₁ ≤ H) (hf : Kf ≤ H)
    (ha : 0 ≤ a) (h₂ : 2 * a ≤ H) : FaceRecord X Z H := by
  have he (r : ℕ) : 0 ≤ Z.e r := (Z.e_pos r).le
  have hη : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  refine ⟨hF.mono hf le_rfl,hr,fun θ z => (R.rays (hZ.ray θ z)).trans ?_,
    fun E j hE => hZ.exists_cap R hK₂ E hE,fun r v θ q hq => ?_,fun r v θ => ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hη)
  · have h₃ := (le_add_right (le_add_right (le_iSup₂ (f := fun q (_ : q ∈ Z.sheet v θ) =>
      ‖Z.f r q θ‖ₑ) q hq))).trans (hE.value r v θ)
    rw [← ofReal_norm] at h₃
    have h₄ : ‖Z.f r q θ‖ ≤ a * Z.e r :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (he r))).mp h₃
    exact h₄.trans (mul_le_mul_of_nonneg_right (by linarith) (he r))
  · refine (add_le_add (le_add_self.trans (hE.value r v θ))
      ((le_add_right le_self_add).trans (hE.source r v θ))).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg ha (he r)) (mul_nonneg ha (he r)),← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (he r))

/-- All estimates on one cap of the given aperture over a signed prefix. -/
theorem capRecord {H₁ Ksh Ca A₀ C₀ : ℝ} (R : PrefixRows H₁ X D) (T : Recorded X D κ)
    (h₀ : 0 ≤ H₁) (hH : 2 * H₁ + 2 * C.tests.sym ≤ K) (hs : 1 ≤ Ksh)
    (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) (h₁ : H₁ ≤ Ksh) (h₂ : C.tests.shear ≤ Ksh)
    (hb : 2 * max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ K)
    (hC : max 1 (max C.tests.fixed C.tests.ray) ≤ Ca) (hA : K ≤ A₀)
    (hC₀ : 4 * max 1 (√K * Ca) ≤ C₀) {U : Event → Sphere → Event [×2]→L[ℝ] ℝ}
    {W : Event → Sphere → Event [×1]→L[ℝ] ℝ}
    (B : (D.uniform.buffer minus).ShearBounds C.χ₀ U X.record.q.η C.tests.shear W)
    (b : Cap Z.transport) (hc : b.c = κ.caps.c) : CapRecord b (Z.localizerAt hs hχ)
      (fun q θ => slots ((D.uniform.buffer minus).innerShear C.χ₀ U q θ))
      (fun q θ => slots ((D.uniform.buffer minus).restShear C.χ₀ U q θ)) Ca A₀ C₀ := by
  obtain ⟨h₃,h₄⟩ := hZ.amplitudes T hs hχ hb hC b hc
  have h₅ : 0 ≤ √K * Ca := mul_nonneg (Real.sqrt_nonneg _)
    (zero_le_one.trans ((le_max_left _ _).trans hC))
  exact ⟨h₃,h₄,hZ.firstOrder R T hH h₀ b hc,hZ.split R h₁ h₂ B b,rayInput hA hC₀ h₅ h₃ h₄⟩

end Base.IsSigned

/-- **Lemma** `st:fd147-3:rays`. The numbers H and `K_sh` and the threshold follow the parameters of
`D₁` before the caps. The estimates of the angular records are the hypothesis `Recorded`. -/
theorem centre_rays (C : IndividualChoices p) : ∃ (H : ℝ) (h₂ : 2 ≤ H) (Ksh : ℝ) (hs : 1 ≤ Ksh)
    (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh),
    2 * max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ H ∧
    C.Small.{u} fun X D κ => Recorded X D κ → RayEstimates X D κ h₂ hs hχ := by
  obtain ⟨H₁,h₁,hP⟩ := exists_prefixRows.{u} C.toDomainChoices
  obtain ⟨Kf,hf,a,ha,η₁,m₁,hZ⟩ := cut_heat.{u} C
  obtain ⟨η₂,m₂,hR⟩ := C.small_of_domain hP
  obtain ⟨Bχ,hBχ⟩ := C.toBaseChoices.exists_slope
  have hy := C.tests.sym_pos
  have hw := C.tests.weight_pos 0 C.tests.zero_mem
  set M := max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) with eM
  have hM : 1 ≤ M := C.tests.one_le_B₀.trans (le_max_left _ _)
  set H := 2 + Kf + 2 * a + 2 * H₁ + 2 * C.tests.sym + C.tests.weight 0 + 2 * M with eH
  have g₂ : 2 ≤ H := by linarith
  have g₃ : 2 * M ≤ H := by linarith
  have g₄ : Kf ≤ H := by linarith
  have g₅ : 2 * a ≤ H := by linarith
  have g₆ : 2 * H₁ + 2 * C.tests.sym ≤ H := by linarith
  have g₇ : a + C.tests.weight 0 ≤ H := by linarith
  have g₈ : H₁ ≤ H := by linarith
  set Ksh := max (max 1 Bχ) (max C.tests.shear H₁) with eK
  have hs : 1 ≤ Ksh := (le_max_left _ _).trans (le_max_left _ _)
  have hχ (x : Space) : ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh :=
    (hBχ x).trans ((le_max_right _ _).trans (le_max_left _ _))
  have s₁ : C.tests.shear ≤ Ksh := (le_max_left _ _).trans (le_max_right _ _)
  have s₂ : H₁ ≤ Ksh := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H,g₂,Ksh,hs,hχ,g₃,min η₁ η₂,⟨lt_min m₁.1 m₂.1,(min_le_left _ _).trans m₁.2⟩,?_⟩
  intro μ ε X D κ hX T
  have hη : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  have R : PrefixRows H₁ X D := hR X D κ (hX.trans (min_le_right _ _))
  have e₁ {x : ℝ} (hx : x ≤ H) : ENNReal.ofReal (x * X.record.q.η) ≤
      ENNReal.ofReal (H * X.record.q.η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx hη)
  have h₀ : 0 ≤ H₁ := zero_le_one.trans h₁
  refine ⟨⟨fun σ => ?_,hχ,fun q hq θ ν => ?_,fun r θ v t ht => ?_,fun θ v t ht =>
    (T.normals θ v ht).trans (e₁ (by linarith)),R.coefficients.trans (e₁ g₈)⟩,fun θ v =>
      (R.row θ v).trans (e₁ g₈),T.shear,fun {K} hK hHK σ => ?_⟩
  · obtain ⟨Z,z₁,z₂,-⟩ := hZ X D κ (hX.trans (min_le_left _ _)) (one_le_two.trans g₂) g₄ σ
    exact ⟨Z,z₁,z₂.mono g₄ le_rfl,fun b hb => z₁.firstOrder R T g₆ h₀ b hb,
      fun U W B b _ => z₁.split R s₂ s₁ B b⟩
  · obtain ⟨h₃,h₄⟩ := R.chord q hq θ ν
    have h₅ : H⁻¹ ≤ 1/2 := by
      rw [one_div]
      exact inv_anti₀ two_pos g₂
    exact ⟨(mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)).trans h₃,
      h₄.trans (mul_le_mul_of_nonneg_right g₂ (norm_nonneg _))⟩
  · obtain ⟨Z,z₁,-,z₃,-⟩ := hZ X D κ (hX.trans (min_le_left _ _)) (one_le_two.trans g₂) g₄ minus
    refine (T.weights z₁ (zero_le_one.trans ha) z₃ r θ v ht).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right g₇ ?_
    rw [Base.e]
    positivity
  · obtain ⟨Z,z₁,z₂,z₃,z₄⟩ := hZ X D κ (hX.trans (min_le_left _ _)) hK (g₄.trans hHK) σ
    exact ⟨Z,z₁,z₁.faceRecord R z₂ z₃ z₄ (g₂.trans hHK) g₈ g₄ (zero_le_one.trans ha) g₅,
      fun hC hA hC₀ U W B b hb => z₁.capRecord R T h₀ (g₆.trans hHK) hs hχ s₂ s₁ (g₃.trans hHK)
        hC hA hC₀ B b hb⟩

end Curvature.Aggregation.PrefixData
