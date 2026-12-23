import Curvature.Optical.FixedFace.CurvatureSize
import Curvature.Optical.FixedFace.ProjectedPointwise

/-!
# Projected cylinder energy on a fixed face

Lemma `st:fd109-1:energy-projections`. The pointwise bounds reduce the energies of the five fields
`κ, κ̄, δ-a_V, δ+a_V, k_P` to the energy of k on the cylinder, to the bulk sources and to the
products `|w|(|k|+|a|)`. The fourth power norm of `|w| ≤ |χ|+|k|+|a|` is bounded by the mixed
estimate for χ, so by Hölder every product is of size η. The caps are bounds at time zero.
-/

open Filter Function Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one two)
open Bel (ChartPoint ChartSpace)
open Bel.Null (alpha beta betaBar rho sigma squareSq vectorSq axis)
open Cylinder (Base domain)
open Heat.Plane (X)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval
open Projection
open Sharp.Frame (SlabField Smooth)
open Tensor (metricNorm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold tangent_finite

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs
local notation "D" => domain s

/-! ## The five fields as combinations of blocks -/

section Pairs

variable {r : ℕ} {F G : SlabField 0 r} {a b c : ℝ}

private theorem pair_value (hz : z ∈ D) (hc : |c| ≤ 1) (h₁ : (𝓗).length F z ≤ a)
    (h₂ : (𝓗).length G z ≤ b) : (𝓗).length (F + c • G) z ≤ a + b :=
  (norm_combination (H := 𝓗) (C.plane_axes v hs hz) (F z) (G z) hc).trans (add_le_add h₁ h₂)

private theorem pair_cov (hf : Smooth s F) (hg : Smooth s G) (hz : z ∈ D) (hc : |c| ≤ 1)
    {W : Base} (h₁ : metricNorm ((𝓗).flat z) ((𝓗).cov F W z) ≤ a)
    (h₂ : metricNorm ((𝓗).flat z) ((𝓗).cov G W z) ≤ b) :
    metricNorm ((𝓗).flat z) ((𝓗).cov (F + c • G) W z) ≤ a + b := by
  rw [cov_combination (H := 𝓗) hf hg c hz W]
  exact (norm_combination (H := 𝓗) (C.plane_axes v hs hz) _ _ hc).trans (add_le_add h₁ h₂)

end Pairs

private theorem unit_neg : |(-1:ℝ)| ≤ 1 := by norm_num
private theorem unit_one : |(1:ℝ)| ≤ 1 := by norm_num

private theorem difference {r : ℕ} (F G : SlabField 0 r) : F - G = F + (-1:ℝ) • G :=
  funext fun z => (sub_eq_add_neg (F z) (G z)).trans
    (congrArg (F z + ·) (neg_one_smul ℝ (G z)).symm)

theorem energyField_one' : C.energyField v 1 =
    mixedTwo C v B.product.k + (-1:ℝ) • screenOne C v (acceleration B) :=
  (C.energyField_one v).trans (difference _ _)

theorem energyField_two' : C.energyField v 2 =
    normalTwo C v B.product.k + (-1:ℝ) • normalOne C v (acceleration B) :=
  (C.energyField_two v).trans (difference _ _)

theorem energyField_three' : C.energyField v 3 =
    normalTwo C v B.product.k + (1:ℝ) • normalOne C v (acceleration B) :=
  (C.energyField_three v).trans (by rw [one_smul])

include hs in
theorem blocks_smooth : Smooth s (normalTwo C v B.product.k) ∧
    Smooth s (mixedTwo C v B.product.k) ∧ Smooth s (normalOne C v (acceleration B)) ∧
      Smooth s (screenOne C v (acceleration B)) := by
  have h₂ := insertion_smooth C v hs (R := fun y => two (B.product.k y))
    (two_smooth B.second_smooth)
  have h₁ := insertion_smooth C v hs (R := fun y => one (acceleration B y))
    (one_smooth (acceleration_smooth B))
  refine ⟨?_,?_,?_,?_⟩
  · rw [normalTwo_eq]
    exact planeField_smooth C v hs (row_smooth (row_smooth h₂))
  · rw [mixedTwo_eq]
    exact planeField_smooth C v hs (row_smooth h₂)
  · rw [normalOne_eq]
    exact planeField_smooth C v hs (row_smooth h₁)
  · rw [screenOne_eq]
    exact planeField_smooth C v hs h₁

/-- Every field is at most `|k|+|a|`. -/
theorem field_value (hz : z ∈ D) : ∀ i : Fin 5,
    (𝓗).length (C.energyField v i) z ≤ C.fieldSize v z := by
  obtain ⟨h₁,h₂,h₃⟩ := C.two_values v hs hz
  obtain ⟨g₁,g₂⟩ := C.one_values v hs hz
  have hn := len_nonneg B.aa (C.faceIn v z)
  intro i
  match i with
  | 0 =>
    rw [C.energyField_zero v]
    exact h₂.trans (le_add_of_nonneg_right hn)
  | 1 =>
    rw [C.energyField_one' v]
    exact C.pair_value v hs hz unit_neg h₂ g₂
  | 2 =>
    rw [C.energyField_two' v]
    exact C.pair_value v hs hz unit_neg h₁ g₁
  | 3 =>
    rw [C.energyField_three' v]
    exact C.pair_value v hs hz unit_one h₁ g₁
  | 4 =>
    rw [C.energyField_four v]
    exact h₃.trans (le_add_of_nonneg_right hn)

/-- The derivatives of every field along the frame `(L,e₁,e₂)`. -/
theorem field_cov (hz : z ∈ D) (j : Fin 3) : ∀ i : Fin 5,
    metricNorm ((𝓗).flat z) ((𝓗).cov (C.energyField v i) ((𝓐).frame z j) z) ≤
      C.derivativeSize v hs z := by
  obtain ⟨h₁,h₂,h₃⟩ := C.second_blocks_cov v hs hz j
  obtain ⟨g₁,g₂⟩ := C.log_blocks_cov v hs hz j
  obtain ⟨s₁,s₂,s₃,s₄⟩ := C.blocks_smooth v hs
  have hn := le_trans (Real.sqrt_nonneg _) g₁
  have he : √(C.spatialSq v hs z) + 2 * (C.turnSize v hs z * len (secondEntries B) (C.faceIn v z)) +
      (2 * B.gradientLength (B.dT B.n) (C.faceIn v z) + 2 * B.hessianLength B.n (C.faceIn v z) +
        2 * (C.turnSize v hs z * len B.aa (C.faceIn v z))) = C.derivativeSize v hs z := by
    rw [derivativeSize,fieldSize]
    ring
  rw [← he]
  intro i
  match i with
  | 0 =>
    rw [C.energyField_zero v]
    exact h₂.trans (le_add_of_nonneg_right hn)
  | 1 =>
    rw [C.energyField_one' v]
    exact C.pair_cov v hs s₂ s₄ hz unit_neg h₂ g₂
  | 2 =>
    rw [C.energyField_two' v]
    exact C.pair_cov v hs s₁ s₃ hz unit_neg h₁ g₁
  | 3 =>
    rw [C.energyField_three' v]
    exact C.pair_cov v hs s₁ s₃ hz unit_one h₁ g₁
  | 4 =>
    rw [C.energyField_four v]
    exact h₃.trans (le_add_of_nonneg_right hn)

theorem field_DL (hz : z ∈ D) (i : Fin 5) :
    (𝓗).length ((𝓗).DL (C.energyField v i)) z ≤ C.derivativeSize v hs z := by
  have h : (𝓗).DL (C.energyField v i) z = (𝓗).cov (C.energyField v i) ((𝓐).frame z 0) z := by
    rw [DL_cov (H := 𝓗),C.plane_n v hs hz]
    rfl
  rw [PlaneEnergy.length,h]
  exact C.field_cov v hs hz 0 i

theorem field_gradient (hz : z ∈ D) (i : Fin 5) :
    (𝓗).length ((𝓗).gradient (C.energyField v i)) z ≤ 2 * C.derivativeSize v hs z :=
  gradient_le (H := 𝓗) (C.plane_axes v hs hz) fun j => C.field_cov v hs hz j.succ i

/-! ## The norms -/

include hs in
theorem fieldSize_continuous : ContinuousOn (C.fieldSize v) D :=
  (C.face_continuous v hs (len_on (U := secondEntries B) fun p => B.kk_smooth p.1 p.2)).add
    (C.face_continuous v hs (len_on B.aa_smooth))

theorem turnSize_continuous : ContinuousOn (C.turnSize v hs) D :=
  ((𝓗).length_continuous (C.shear_smooth v hs)).add (C.fieldSize_continuous v hs)

variable {C v hs}

/-- The bulk norms of the undifferentiated size. -/
theorem Sources.field {e : ℝ} (H : C.Sources v hs e) (he : 0 ≤ e) :
    eLpNorm (C.fieldSize v) 2 (𝓗).ν ≤ ENNReal.ofReal (2 * e) ∧
      eLpNorm (C.fieldSize v) 4 (𝓗).ν ≤ ENNReal.ofReal (2 * e) := by
  have hk := C.ν_measurable v hs (C.face_continuous v hs
    (len_on (U := secondEntries B) fun p => B.kk_smooth p.1 p.2))
  have ha := C.ν_measurable v hs (C.face_continuous v hs (len_on B.aa_smooth))
  have h₂ : ENNReal.ofReal e + ENNReal.ofReal e = ENNReal.ofReal (2 * e) := by
    rw [← ENNReal.ofReal_add he he,two_mul]
  exact ⟨((eLpNorm_add_le hk ha (by norm_num)).trans (add_le_add H.second_two H.log_two)).trans_eq
      h₂,((eLpNorm_add_le hk ha (by norm_num)).trans
        (add_le_add H.second_four H.log_four)).trans_eq h₂⟩

/-- The fourth power norm of the rotation of V. -/
theorem Sources.turn {e a : ℝ} (H : C.Sources v hs e) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hχ : (𝓗).E (C.shear v) ≤ ENNReal.ofReal a) : eLpNorm (C.turnSize v hs) 4 (𝓗).ν ≤
      ENNReal.ofReal (PlaneEnergy.firstCost K * a + 2 * e) := by
  have hc := (PlaneEnergy.firstCost_pos C.one_le).le
  have h₁ : eLpNorm ((𝓗).length (C.shear v)) 4 (𝓗).ν ≤
      ENNReal.ofReal (PlaneEnergy.firstCost K * a) := by
    rw [ENNReal.ofReal_mul hc]
    exact (le_add_self.trans ((𝓗).first_four (C.shear_smooth v hs))).trans (mul_le_mul_right hχ _)
  refine (eLpNorm_add_le
    (C.ν_measurable v hs ((𝓗).length_continuous (C.shear_smooth v hs)))
      (C.ν_measurable v hs (C.fieldSize_continuous v hs)) (by norm_num)).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hc ha) (mul_nonneg zero_le_two he)]
  exact add_le_add h₁ (H.field he).2

/-- The square norm of the bound for the derivatives. -/
theorem Sources.derivative {e a w : ℝ} (H : C.Sources v hs e) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hw : 0 ≤ w) (hk : eLpNorm (fun z => √(C.spatialSq v hs z)) 2 (𝓗).ν ≤ ENNReal.ofReal a)
    (hV : eLpNorm (C.turnSize v hs) 4 (𝓗).ν ≤ ENNReal.ofReal w) :
    eLpNorm (C.derivativeSize v hs) 2 (𝓗).ν ≤ ENNReal.ofReal (a + 4 * e + 4 * w * e) := by
  have m₁ := C.ν_measurable v hs (C.spatialSq_continuous v hs).sqrt
  have m₂ := C.ν_measurable v hs (C.face_continuous v hs
    (B.gradientLength_continuous (B.dT_smooth B.lapse_smooth)))
  have m₃ := C.ν_measurable v hs (C.face_continuous v hs
    (B.hessianLength_continuous B.lapse_smooth))
  have m₄ := C.ν_measurable v hs (C.turnSize_continuous v hs)
  have m₅ := C.ν_measurable v hs (C.fieldSize_continuous v hs)
  have h₁ := combination_norm m₁ m₂ zero_le_one zero_le_two ha he hk H.time
  have h₂ := combination_norm m₃ (m₄.mul m₅) zero_le_two zero_le_two he
    (mul_nonneg hw (mul_nonneg zero_le_two he)) H.hessian
      (product_norm m₄ m₅ hw hV (H.field he).2)
  have hf : C.derivativeSize v hs = (fun z => 1 * √(C.spatialSq v hs z) +
      2 * B.gradientLength (B.dT B.n) (C.faceIn v z)) + fun z =>
        2 * B.hessianLength B.n (C.faceIn v z) + 2 * (C.turnSize v hs z * C.fieldSize v z) := by
    funext z
    rw [Pi.add_apply,derivativeSize]
    ring
  rw [hf]
  refine (eLpNorm_add_le ((m₁.const_mul 1).add (m₂.const_mul 2))
    ((m₃.const_mul 2).add ((m₄.mul m₅).const_mul 2)) (by norm_num)).trans
      ((add_le_add h₁ h₂).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The cap norms of the undifferentiated size. -/
theorem field_cap {e : ℝ} (he : 0 ≤ e)
    (hk : C.sectionSize v hs (secondEntries B) 0 ≤ ENNReal.ofReal e)
    (ha : C.sectionSize v hs B.aa 0 ≤ ENNReal.ofReal e) :
    eLpNorm (fun x => C.fieldSize v (0,x)) 2 ((𝓗).area 0) ≤ ENNReal.ofReal (2 * e) ∧
      eLpNorm (fun x => C.fieldSize v (0,x)) 4 ((𝓗).area 0) ≤ ENNReal.ofReal (2 * e) := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hs.1.le.trans hs.2⟩
  have m₁ : AEStronglyMeasurable (fun x => len (secondEntries B) (C.faceIn v (0,x)))
      ((𝓗).area 0) := (C.section_continuous v
        (len_on (U := secondEntries B) fun p => B.kk_smooth p.1 p.2) h₀).aestronglyMeasurable
  have m₂ : AEStronglyMeasurable (fun x => len B.aa (C.faceIn v (0,x))) ((𝓗).area 0) :=
    (C.section_continuous v (len_on B.aa_smooth) h₀).aestronglyMeasurable
  have h₂ : ENNReal.ofReal e + ENNReal.ofReal e = ENNReal.ofReal (2 * e) := by
    rw [← ENNReal.ofReal_add he he,two_mul]
  exact ⟨((eLpNorm_add_le m₁ m₂ (by norm_num)).trans (add_le_add
      ((le_add_self.trans le_self_add).trans hk)
        ((le_add_self.trans le_self_add).trans ha))).trans_eq h₂,
    ((eLpNorm_add_le m₁ m₂ (by norm_num)).trans (add_le_add
      (le_add_self.trans hk) (le_add_self.trans ha))).trans_eq h₂⟩

/-- The energy of one field from the pointwise bounds. -/
theorem field_energy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : eLpNorm (C.fieldSize v) 2 (𝓗).ν ≤ ENNReal.ofReal a)
    (h₂ : eLpNorm (C.derivativeSize v hs) 2 (𝓗).ν ≤ ENNReal.ofReal b)
    (h₃ : eLpNorm (fun x => C.fieldSize v (0,x)) 2 ((𝓗).area 0) ≤ ENNReal.ofReal c ∧
      eLpNorm (fun x => C.fieldSize v (0,x)) 4 ((𝓗).area 0) ≤ ENNReal.ofReal c) (i : Fin 5) :
    (𝓗).E (C.energyField v i) ≤ ENNReal.ofReal (a + 3 * b + 2 * c) := by
  have hn {r : ℕ} (F : SlabField 0 r) (z : Base) : ‖(𝓗).length F z‖ = (𝓗).length F z :=
    Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have b₁ : (𝓗).bulk (C.energyField v i) 2 ≤ ENNReal.ofReal a := by
    refine (eLpNorm_mono_ae_real ?_).trans h₁
    filter_upwards [C.ν_domain v hs] with z hz
    rw [hn]
    exact C.field_value v hs hz i
  have b₂ : (𝓗).bulk ((𝓗).gradient (C.energyField v i)) 2 ≤ ENNReal.ofReal (2 * b) := by
    refine (eLpNorm_mono_ae_real (g := fun z => 2 * C.derivativeSize v hs z) ?_).trans ?_
    · filter_upwards [C.ν_domain v hs] with z hz
      rw [hn]
      exact C.field_gradient v hs hz i
    · refine (eLpNorm_const_smul (2:ℝ) (C.derivativeSize v hs) 2 (𝓗).ν).trans_le ?_
      rw [Real.enorm_eq_ofReal zero_le_two,ENNReal.ofReal_mul zero_le_two]
      exact mul_le_mul_right h₂ _
  have b₃ : (𝓗).bulk ((𝓗).DL (C.energyField v i)) 2 ≤ ENNReal.ofReal b := by
    refine (eLpNorm_mono_ae_real ?_).trans h₂
    filter_upwards [C.ν_domain v hs] with z hz
    rw [hn]
    exact C.field_DL v hs hz i
  have h₀ (x : X) : ((0:ℝ),x) ∈ D := ⟨left_mem_Icc.mpr hs.1.le,mem_univ _⟩
  have b₄ (p : ℝ≥0∞) : (𝓗).cap (C.energyField v i) p ≤
      eLpNorm (fun x => C.fieldSize v (0,x)) p ((𝓗).area 0) :=
    eLpNorm_mono_real fun x => (hn _ _).trans_le (C.field_value v hs (h₀ x) i)
  rw [PlaneEnergy.E_eq]
  refine (add_le_add (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) ((b₄ 2).trans h₃.1))
    ((b₄ 4).trans h₃.2)).trans ?_
  rw [← ENNReal.ofReal_add ha (by positivity),← ENNReal.ofReal_add (by positivity) hb,
    ← ENNReal.ofReal_add (by positivity) hc,← ENNReal.ofReal_add (by positivity) hc]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

variable (C v hs)

/-! ## The curvature hypothesis -/

/-- The sizes are the lengths of `α,β,ρ,ς,β̲` in `st:mainresultpres:retained-null:algebra`, for
every frame `(T,V,e₁,e₂)` of volume one. -/
theorem curvatureSizes_screen (hz : z ∈ D) {b : Basis Slot ℝ (TangentSpace model (C.face v z))}
    {o : Orientation ℝ (TangentSpace model (C.face v z)) Slot}
    (hb : Observer.LorentzFrame (metric B (C.face v z)).toBilinForm b 0)
    (h₀ : dι (C.face v z) (b 0) = B.T (C.faceIn v z))
    (h₃ : dι (C.face v z) (b 3) = (0,V B C.U (C.faceIn v z)))
    (ho : Bel.volume ((𝓐).metric.toSmoothMetric.flat (C.face v z)) o
      ![b 0,b 3,axis b 0,axis b 1] = 1) :
    C.curvatureSizes v hs z = ![√(squareSq (alpha b (C.riemann v hs z))),
      √(vectorSq (beta b (C.riemann v hs z))),|rho b (C.riemann v hs z)|,
        |sigma b (C.riemann v hs z) ((𝓐).metric.toSmoothMetric.flat (C.face v z)) o|,
          √(vectorSq (betaBar b (C.riemann v hs z)))] := by
  rw [C.curvatureSizes_eq v hs hz hb h₀ h₃,GoodRows.sizes,ScreenAlgebra.orientation hb ho]

/-- Minkowski's inequality for the five sizes. -/
theorem curvatureSize_sum : eLpNorm (C.curvatureSize v hs) 2 (𝓗).ν ≤
    ∑ i, eLpNorm (fun z => C.curvatureSizes v hs z i) 2 (𝓗).ν := by
  have h : C.curvatureSize v hs = ∑ i, fun z => C.curvatureSizes v hs z i := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [h]
  exact eLpNorm_sum_le (fun i _ => C.ν_measurable v hs (C.curvatureSizes_continuous v hs i))
    (by norm_num)

end Charts

/-- **Lemma** `st:fd109-1:energy-projections`. The five fields are `κ, κ̄, δ-a_V, δ+a_V, k_P` and
`F.plane.E` is the sum of the bulk norms of the field, of its section gradient and of its
derivative along L for `n dt dA_t`, and of the square and fourth power norms on the initial
section. The curvature bound can be given for the sum of the sizes or for the five norms. -/
theorem energy_projections (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      (eLpNorm (C.curvatureSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal η ∨
        ∑ i, eLpNorm (fun z => C.curvatureSizes v F.time z i) 2 F.plane.ν ≤ ENNReal.ofReal η) →
          ∑ i, F.plane.E (C.energyField v i) ≤ ENNReal.ofReal (c*η) := by
  obtain ⟨c₁,h₁,H₁⟩ := cylinder_energy K Λ hK hΛ
  obtain ⟨c₂,h₂,H₂⟩ := bulk_sources K Λ hK hΛ
  obtain ⟨c₃,h₃,H₃⟩ := entry_cap K Λ hK hΛ
  have hK₀ := zero_lt_one.trans_le hK
  have hχ := PlaneEnergy.firstCost_pos hK
  let w := PlaneEnergy.firstCost K * (1+K) + 2 * c₂
  have hw : 0 < w := by positivity
  refine ⟨5 * (2 * c₂ + 3 * (c₁ + 4 * c₂ + 4 * w * c₂) + 2 * (2 * c₃)),by positivity,
    fun S η B C v s h F hG => ?_⟩
  have hη := B.range.1
  have hη₁ := B.range.2
  have e₁ : 0 ≤ c₁ * η := mul_nonneg h₁.le hη
  have e₂ : 0 ≤ c₂ * η := mul_nonneg h₂.le hη
  have e₃ : 0 ≤ c₃ * η := mul_nonneg h₃.le hη
  have hG' : eLpNorm (C.curvatureSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal η :=
    hG.elim id fun h => (C.curvatureSize_sum v F.time).trans h
  have hk := le_add_self.trans (H₁ S η B C v s h F hG')
  have H := H₂ S η B C v s h F
  obtain ⟨hs,-,-⟩ := H₃ S η B C v s h F
  obtain ⟨hs₁,hs₂,-⟩ := hs 0 (left_mem_Icc.mpr F.time.1.le)
  have hE : F.plane.E (C.shear v) ≤ ENNReal.ofReal (1+K) := by
    have hi := F.initial
    have hb := F.energy
    rw [PlaneEnergy.E_eq,add_assoc (F.plane.bulk (C.shear v) 2 + _ + _)]
    refine (add_le_add hb hi).trans ?_
    rw [← ENNReal.ofReal_add F.small.1 (by positivity)]
    refine ENNReal.ofReal_le_ofReal (add_le_add (F.small.2.trans (by norm_num)) ?_)
    exact mul_le_of_le_one_right hK₀.le hη₁
  have hV : eLpNorm (C.turnSize v F.time) 4 F.plane.ν ≤ ENNReal.ofReal w := by
    refine (H.turn e₂ (by positivity) hE).trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right h₂.le hη₁) zero_le_two)
  have hD := H.derivative e₂ e₁ hw.le hk hV
  have hi (i : Fin 5) := Charts.field_energy (mul_nonneg zero_le_two e₂) (by positivity)
    (mul_nonneg zero_le_two e₃) (H.field e₂).1 hD (Charts.field_cap e₃ hs₁ hs₂) i
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show ((5:ℕ) : ℝ≥0∞) = ENNReal.ofReal 5 by simp,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The form used in `st:first-optical:fixed-ordinary:energy` and `st:fb115-1:broad-ordinary`: for
each of the five fields the energy, the two ray suprema and the fourth power bulk norm. -/
theorem field_norms (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      (eLpNorm (C.curvatureSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal η ∨
        ∑ i, eLpNorm (fun z => C.curvatureSizes v F.time z i) 2 F.plane.ν ≤ ENNReal.ofReal η) →
          ∀ i, F.plane.E (C.energyField v i) + F.plane.S (C.energyField v i) +
            (F.plane.mixed (C.energyField v i) 4 + F.plane.bulk (C.energyField v i) 4) ≤
              ENNReal.ofReal (c*η) := by
  obtain ⟨c,hc,H⟩ := energy_projections K Λ hK hΛ
  have h₁ := PlaneEnergy.firstCost_pos hK
  refine ⟨(1 + 2 * PlaneEnergy.firstCost K) * c,by positivity,fun S η B C v s h F hG i => ?_⟩
  have hη := B.range.1
  have hf := C.energyField_smooth v F.time i
  have hE : F.plane.E (C.energyField v i) ≤ ENNReal.ofReal (c*η) :=
    (Finset.single_le_sum (f := fun i => F.plane.E (C.energyField v i))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans (H S η B C v s h F hG)
  have hS : F.plane.S (C.energyField v i) ≤
      ENNReal.ofReal (PlaneEnergy.firstCost K) * ENNReal.ofReal (c*η) := by
    refine (F.plane.first_two hf).trans (mul_le_mul_right (le_trans ?_ hE) _)
    rw [PlaneEnergy.E_eq]
    exact (add_comm _ _).trans_le ((add_le_add le_add_self le_rfl).trans le_self_add)
  have h₄ := (F.plane.first_four hf).trans (mul_le_mul_right hE _)
  refine (add_le_add (add_le_add hE hS) h₄).trans ?_
  rw [← ENNReal.ofReal_mul h₁.le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Curvature.Optical.FixedFace
