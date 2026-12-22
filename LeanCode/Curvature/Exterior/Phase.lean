import Curvature.Exterior.Coefficients
import Curvature.Exterior.Phase.Chart
import Curvature.Exterior.Phase.Input
import Curvature.Exterior.Phase.Physical

/-!
# Phase from the original affine exterior cap

Proposition 70.35 (`st:a16-exterior:phase`). Use the given
coefficient witnesses for the whole argument. The small parameter is
chosen using only the second coefficient bound. The two additional
estimates enlarge the sixth constant and no other one.
-/

open Filter Metric Set
open scoped Real
noncomputable section

namespace Curvature.Exterior.Phase

open Optical.NormalData (Family)
open PhaseScales (one_le_radius)

variable {Λ K R₀ ηb η : ℝ} {B B' : ℕ → ℝ} {p : Parameters} {jb j m : ℕ}
    {f : Fields} {u : Family}

def cap (B : ℕ → ℝ) (i : ℕ) : {x : ℝ // 1 ≤ x} :=
  ⟨PhaseScales.D B i,PhaseScales.one_le_D B i⟩

theorem cap_congr (he : B m = B' m) : cap B m = cap B' m :=
  Subtype.ext (PhaseScales.D_congr he)

def chartCost (hΛ : 1 ≤ Λ) (m : ℕ) (D₂ D : {x : ℝ // 1 ≤ x}) :=
  (Chart.estimate m hΛ D₂.property D.property).choose

def supplement (hΛ : 1 ≤ Λ) (D₂ D₆ : {x : ℝ // 1 ≤ x}) :=
  (Chart.extra hΛ D₂.property D₆.property).choose

def cost (hΛ : 1 ≤ Λ) (B : ℕ → ℝ) (m : ℕ) :=
  max (mainCost m (chartCost hΛ m (cap B 2) (cap B (m+1))))
    (if m = 6 then extraCost (supplement hΛ (cap B 2) (cap B 6)) else 0)

def smallness (hΛ : 1 ≤ Λ) (K ηb : ℝ) (D₂ : {x : ℝ // 1 ≤ x}) :=
  PhaseScales.threshold ηb K (Chart.low hΛ D₂.property)

theorem cost_pos (hΛ : 1 ≤ Λ) (B : ℕ → ℝ) (m : ℕ) :
    0 < cost hΛ B m :=
  (mainCost_pos _ (zero_lt_one.trans_le
    (Chart.estimate m hΛ (cap B 2).property (cap B (m+1)).property).choose_spec.1)).trans_le
      (le_max_left _ _)

theorem cost_congr (hΛ : 1 ≤ Λ) (hm : 1 ≤ m) (he : ∀ i ≤ m+1, B i = B' i) :
    cost hΛ B m = cost hΛ B' m := by
  unfold cost
  rw [cap_congr (he 2 (by omega)),cap_congr (he (m+1) le_rfl)]
  by_cases h : m = 6
  · rw [cap_congr (he 6 (by omega))]
  · rw [if_neg h,if_neg h]

theorem smallness_mem (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hb : 0 < ηb) (B : ℕ → ℝ) :
    smallness hΛ K ηb (cap B 2) ∈ Ioc (0:ℝ) ηb :=
  PhaseScales.threshold_mem hb hK (Chart.one_le_low hΛ (cap B 2).property)

def Conclusion (p : Parameters) (R₀ : ℝ) (j₀ : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ {η : ℝ} {f : Fields} (h : Prefix p η f), η ≤ ε →
    ∀ {u : Family} (hu : PhaseInput f R₀ u), ∀ j, radius j₀ ≤ radius j →
      (∀ m : ℕ, 1 ≤ m → Pointwise h.input hu j m (C m)) ∧ Additional h.input hu j (C 6)

/-- The given coefficient witnesses are used directly. In particular
the time and radius choices remain fixed as the derivative order varies. -/
theorem apply_witness (h : Coefficients.Witness p jb ηb B) {j₀ : ℕ}
    (hj₀ : max (2*radius jb) (max (2*R₀) (16*√p.Λ)) < radius j₀) :
    Conclusion p R₀ j₀ (smallness p.ellipticity p.K ηb (cap B 2)) (cost p.ellipticity B) := by
  intro η f hp he u hu j hj
  have hη := he.trans (smallness_mem p.ellipticity p.size h.small.1 B).2
  obtain ⟨hb,hR,hΛ⟩ := PhaseScales.radius_bounds hj₀ hj
  have hi := PhaseScales.small hp.input (Chart.one_le_low p.ellipticity (cap B 2).property) he j
  let d := hp.input.phase hu (one_le_radius j)
  have hc (i : ℕ) : Chart.Coefficients d i (cap B i).val (f.enlarged η j) :=
    coefficients hp.input hu (h.positive i) (h.estimates hp hη j hb i _ Subset.rfl).1
  constructor
  · intro m _
    have H := (Chart.estimate m p.ellipticity (cap B 2).property (cap B (m+1)).property).choose_spec
    exact pointwise hp.input hu (zero_le_one.trans H.1) (le_max_left _ _)
      (H.2 d hR hΛ hi.1 hi.2.1 (hc 2) (hc (m+1)))
  · have H := (Chart.extra p.ellipticity (cap B 2).property (cap B 6).property).choose_spec
    apply additional hp.input hu _ (H.2 d (hp.input.phase_maximal hu (one_le_radius j))
      hR hΛ hi.1 hi.2.1 (hc 2) (hc 6))
    simp only [cost]
    exact le_max_right _ _

theorem phase (h : Coefficients.Witness p jb ηb B) (R₀ : ℝ) :
    ∃ j₀ : ℕ, 2 * radius jb ≤ radius j₀ ∧
      smallness p.ellipticity p.K ηb (cap B 2) ∈ Ioc (0:ℝ) ηb ∧
      (∀ m, 0 < cost p.ellipticity B m) ∧
      Conclusion p R₀ j₀ (smallness p.ellipticity p.K ηb (cap B 2)) (cost p.ellipticity B) := by
  obtain ⟨j₀,hj⟩ := PhaseScales.choose (radius jb) R₀ p.Λ
  exact ⟨j₀,(le_max_left _ _).trans hj.le,smallness_mem _ p.size h.small.1 B,
    cost_pos _ _,apply_witness h hj⟩

/-- Choose both thresholds uniformly for the data sharing the first
thirteen entries of the initial bound sequence. At each fixed higher
order `cost_congr` supplies the dependence on the coefficient list. -/
theorem uniform (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (R₀ : ℝ)
    (low : ℕ → ℝ) (ha : 0 ≤ low 3) :
    ∃ (jb j₀ : ℕ) (ηb ε : ℝ) (D : (ℕ → ℝ) → ℕ → ℝ),
      2 * radius jb ≤ radius j₀ ∧
      (∀ A A' m, (∀ i ≤ m+10, A i = A' i) → D A m = D A' m) ∧
      ∀ p : Parameters, p.Λ = Λ → p.K = K → (∀ i ≤ 12, p.A i = low i) →
        Coefficients.Witness p jb ηb (D p.A) ∧ ε ∈ Ioc (0:ℝ) ηb ∧
        Conclusion p R₀ j₀ ε (cost hΛ (D p.A)) := by
  obtain ⟨jb,ηb,D,he,h⟩ := Coefficients.coefficients hΛ hK low ha
  obtain ⟨j₀,hj⟩ := PhaseScales.choose (radius jb) R₀ Λ
  refine ⟨jb,j₀,ηb,smallness hΛ K ηb (cap (D low) 2),D,
    (le_max_left _ _).trans hj.le,he,?_⟩
  intro p hl hk hlw
  have hw := h p hl hk (fun i hi => hlw i (by omega))
  have hc := cap_congr (he p.A low 2 hlw)
  refine ⟨hw,smallness_mem _ hK hw.small.1 _,?_⟩
  subst Λ K
  rw [← hc]
  exact apply_witness hw hj

end Curvature.Exterior.Phase
