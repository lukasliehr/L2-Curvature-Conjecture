import Curvature.Connection.Temporal.Improvement.NormalRate
import Curvature.Connection.Temporal.Improvement.Result
import Curvature.Connection.Temporal.Improvement.TimeGrowth
import Curvature.LowReference.Prefix.ConnectionData
import Curvature.LowReference.Prefix.LeafBounds

/-!
# Improved connection energies on a prefix

Lemma `st:fd180-2:connection`. The thresholds `d₄` and `δ₄` are the minima of the thresholds of the
remainder lemma and of the temporal theorem at `(K₀,R_b)`, so they depend on the low choices only
and are fixed before `C₁`. The temporal theorem bounds `Φ₄` and the supremum of `|A₀|`. The curl
identity bounds `dA`, the formula for `TA_i` with Hölder's inequality at `(4,4,2)` bounds `TA`, and
integration of `∂_t A = n TA` from the initial leaf bounds `A`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Bel (ChartPoint)
open Connection.Temporal.Improvement (temporal_improvement)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.Lapse.Framed (len len_nonneg)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The full frame derivatives consist of the spatial and the normal ones. -/
theorem full_leaf {s t : ℝ} (B : Framed s) {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (ht : t ∈ Icc 0 s) :
    B.leafSize t 2 (B.full U) ≤ B.leafSize t 2 (B.d U) + B.leafSize t 2 (B.dt U) := by
  have h₁ : BorelArray s (B.d U) := .of_continuous fun i => (B.d_smooth hU i).continuousOn
  have h₂ : BorelArray s (B.dt U) := .of_continuous fun i => (B.timeArray_smooth hU i).continuousOn
  refine (eLpNorm_mono_real (g := fun x => len (B.d U) (t,x) + len (B.dt U) (t,x))
    fun x => ?_).trans (eLpNorm_add_le (h₁.slice ht).aestronglyMeasurable
      (h₂.slice ht).aestronglyMeasurable one_le_two)
  refine (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le ?_
  have ha := len_nonneg (B.d U) (t,x)
  have hb := len_nonneg (B.dt U) (t,x)
  refine (sq_le_sq₀ (len_nonneg (B.full U) (t,x)) (add_nonneg ha hb)).mp ?_
  rw [ReferenceData.full_square B U ⟨ht,mem_univ x⟩]
  nlinarith [mul_nonneg ha hb]

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The measures of the leaves agree in the original labels. -/
theorem leaf_initial {r : ℝ} (hr : r ∈ Icc 0 N.S) :
    N.datum.framed.leaf r = N.datum.framed.leaf 0 := by
  have h₀ : (0:ℝ) ∈ Icc 0 N.S := ⟨le_rfl,N.length.1.le⟩
  rw [N.datum.framed.leaf_volume hr,N.datum.framed.leaf_volume h₀,N.volume_eq hr h₀]

variable {N}

/-- The normal derivative of the spatial connection on a leaf, by the formula for `TA_i`. -/
theorem normalRate_le {a b e t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (ht : t ∈ Icc 0 N.S)
    (h₁ : N.datum.framed.leafSize t 2 (N.datum.framed.d N.datum.framed.pairs₀) ≤ ENNReal.ofReal a)
    (h₂ : N.datum.framed.leafSize t 2 N.datum.framed.R ≤ ENNReal.ofReal b)
    (h₃ : N.datum.framed.leafSize t 4 N.datum.framed.pairs ≤ ENNReal.ofReal e)
    (h₄ : N.datum.framed.leafSize t 4 N.datum.framed.pairs₀ ≤ ENNReal.ofReal e) :
    N.datum.framed.leafSize t 2 (N.datum.framed.dt N.datum.framed.pairs) ≤
      ENNReal.ofReal (a + b + 1080*e^2) := by
  refine (N.datum.framed.rate_leaf N.datum.normalData.maximal ht).trans ?_
  have h₅ : ENNReal.ofReal 270 * (N.datum.framed.leafSize t 4 N.datum.framed.pairs +
      N.datum.framed.leafSize t 4 N.datum.framed.pairs₀) ^ 2 ≤ ENNReal.ofReal (1080*e^2) := by
    refine (mul_le_mul_right (pow_le_pow_left' (add_le_ofReal he he h₃ h₄) 2) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (add_nonneg he he),← ENNReal.ofReal_mul (by norm_num)]
    exact congrArg _ (by ring)
  exact add_le_ofReal (add_nonneg ha hb) (by positivity) (add_le_ofReal ha hb h₁ h₂) h₅

/-- The spatial connection on a leaf, from the initial leaf and the bound of `TA`. -/
theorem spatial_growth {k t : ℝ} (hk : 0 ≤ k) (ht : t ∈ Icc 0 N.S) (h : ∀ r ∈ Icc 0 N.S,
    N.datum.framed.leafSize r 2 (N.datum.framed.dt N.datum.framed.pairs) ≤ ENNReal.ofReal k) :
    N.datum.framed.leafSize t 2 N.datum.framed.pairs ≤ ENNReal.ofReal (L.CI*ε + k) := by
  have hC : 0 ≤ L.CI*ε := mul_nonneg (zero_le_one.trans L.one_le_CI) N.scale.1.le
  refine (N.datum.framed.leafSize_growth N.datum.framed.pairs_smooth
    (fun z hz => (N.outputs.lapse z hz).2) (fun r hr => N.leaf_initial hr) ht
      fun r hr => h r ⟨hr.1,hr.2.trans ht.2⟩).trans ?_
  refine add_le_ofReal hC hk N.initial_pairs ?_
  rw [← ENNReal.ofReal_mul hk]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hk (ht.2.trans N.length.2))

end Record

/-- The seven norms of `A₀` by the two sums of the temporal theorem. -/
private theorem temporal_sum {a₁ a₂ a₃ a₄ a₅ a₆ a₇ s : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₂ : a₂ ≤ s) (h₄ : a₄ ≤ s) (h : a₁ + s + a₅ ≤ ENNReal.ofReal x)
    (h' : a₃ + a₆ + a₇ ≤ ENNReal.ofReal y) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ≤ ENNReal.ofReal (2*x + y) := by
  have e₁ : a₄ ≤ ENNReal.ofReal x := (h₄.trans (le_add_self.trans le_self_add)).trans h
  have e₂ : a₁ + a₂ + a₅ ≤ ENNReal.ofReal x := (add_le_add (add_le_add le_rfl h₂) le_rfl).trans h
  refine (le_of_eq ?_).trans (add_le_ofReal (add_nonneg hx hx) hy (add_le_ofReal hx hx e₂ e₁) h'
    |>.trans_eq (by rw [two_mul]))
  ring

/-- The constant of the bound of `Φ₃`. Here `m = Mε`, `q = ε + Mm²` and `r = √2`. -/
private theorem spatial_cost {a b c₀ c₁ e k q r ε x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h₀ : 0 ≤ c₀)
    (h₁ : 0 ≤ c₁) (he : k = b*x + c₁*q + 1080*(e^2*x)) (hr : r ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q)
    (hx : x ≤ q) : a*ε + k + (c₀*x + r*(c₁*q) + k) ≤ (a + 3*b + 2160*e^2 + c₀ + 4*c₁)*q := by
  have i₁ := mul_le_mul_of_nonneg_left hε ha
  have i₂ := mul_le_mul_of_nonneg_left hx hb
  have i₃ := mul_le_mul_of_nonneg_left hx (sq_nonneg e)
  have i₄ := mul_le_mul_of_nonneg_left hx h₀
  have i₅ := mul_le_mul_of_nonneg_right hr (mul_nonneg h₁ hq)
  have i₆ := mul_nonneg hb hq
  rw [he]
  linarith

/-- **Lemma** `st:fd180-2:connection`. The thresholds depend on the low choices only. The constant C
depends on the low choices, on `C₁` and on the fixed bound `C_src` of the numerical source lists,
which is one constant of the library and not a parameter. The size is `m = Mε`. The three
conclusions are `Φ₃(S) ≤ C(ε+Mm²)`, `Φ₄(S) ≤ CMm²` and `|A₀| ≤ Cm²` at every point of the closed
slab. -/
theorem connection_improvement (Q : PrefixChoices p) : ∃ d₄ δ₄ : ℝ, 0 < d₄ ∧ 0 < δ₄ ∧
    ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ C : ℝ, 1 ≤ C ∧ ∀ {M d ε : ℝ} (N : Prefix.{u} Q M d ε),
      d ≤ d₄ → M*ε ≤ δ₄ →
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b1) +
          N.record.datum.framed.mixed ⊤ 2
            (N.record.datum.framed.d (N.record.datum.framed.d N.record.potentials)) ≤
        ENNReal.ofReal (C₁*(ε + M*(M*ε)^2)) →
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b3) ≤
          ENNReal.ofReal (C*(ε + M*(M*ε)^2)) ∧
        N.record.datum.R.Φ N.record.length.1 le_rfl (some .b4) ≤
          ENNReal.ofReal (C*(M*(M*ε)^2)) ∧
        ∀ z ∈ slab N.record.S, len N.record.datum.framed.pairs₀ z ≤ C*(M*ε)^2 := by
  obtain ⟨Cₗ,hCₗ,leaf⟩ := leaf_bounds.{u} Q.low
  obtain ⟨d₂,δ₂,Cᵣ,hd₂,hδ₂,-,hCᵣ,rem⟩ := remainder_bounds.{u} Q
  obtain ⟨d₀,m₀,Cₜ,hd₀,hm₀,hCₜ,temp⟩ := temporal_improvement Q.low.one_le_K₀ Q.low.exterior.jb
  refine ⟨min d₂ d₀,min δ₂ m₀,lt_min hd₂ hd₀,lt_min hδ₂ hm₀,fun C₁ hC₁ => ?_⟩
  have hCI := Q.low.one_le_CI
  refine ⟨Q.low.CI + 3*Cₜ + 2160*Cₗ^2 + Cᵣ + 4*C₁,by nlinarith [sq_nonneg Cₗ],?_⟩
  intro M d ε N hd hm h
  let B := N.record.datum.framed
  have H := leaf N.record
  have R := rem N (hd.trans (min_le_left _ _)) (hm.trans (min_le_left _ _))
  obtain ⟨-,-,top,first,second,-⟩ :=
    temp N.record.referenceData (hd.trans (min_le_right _ _)) (hm.trans (min_le_right _ _))
  change ∀ z ∈ slab N.record.S, len B.pairs₀ z ≤ Cₜ*(M*ε)^2 at top
  change B.mixed ⊤ 4 B.pairs₀ + eLpNorm (fun t => B.leafSize t 2 (B.d B.pairs₀) +
    B.leafSize t 3 (B.d B.pairs₀)) ⊤ (volume.restrict (Icc 0 N.record.S)) +
      B.mixed ⊤ (3/2) (B.d (B.d B.pairs₀)) ≤ ENNReal.ofReal (Cₜ*(M*ε)^2) at first
  change B.mixed 2 ⊤ B.pairs₀ + B.mixed 2 pE B.Y + B.mixed 2 sE (B.d B.Y) ≤
    ENNReal.ofReal (Cₜ*(M*(M*ε)^2)) at second
  have hM := N.one_le
  have hε : 0 ≤ ε := N.record.scale.1.le
  have hsq : 0 ≤ (M*ε)^2 := sq_nonneg _
  have hle : (M*ε)^2 ≤ M*(M*ε)^2 := le_mul_of_one_le_left hsq hM
  have hCₗ₂ : 0 ≤ Cₗ^2 := sq_nonneg _
  have hC : Cₜ ≤ Q.low.CI + 3*Cₜ + 2160*Cₗ^2 + Cᵣ + 4*C₁ := by linarith
  have hC' : 3*Cₜ ≤ Q.low.CI + 3*Cₜ + 2160*Cₗ^2 + Cᵣ + 4*C₁ := by linarith
  have s₂ : B.mixed ⊤ 2 (B.d B.pairs₀) ≤ eLpNorm (fun t => B.leafSize t 2 (B.d B.pairs₀) +
      B.leafSize t 3 (B.d B.pairs₀)) ⊤ (volume.restrict (Icc 0 N.record.S)) :=
    eLpNorm_mono_enorm fun t => by simp only [enorm_eq_self]; exact le_self_add
  have s₃ : B.mixed ⊤ 3 (B.d B.pairs₀) ≤ eLpNorm (fun t => B.leafSize t 2 (B.d B.pairs₀) +
      B.leafSize t 3 (B.d B.pairs₀)) ⊤ (volume.restrict (Icc 0 N.record.S)) :=
    eLpNorm_mono_enorm fun t => by simp only [enorm_eq_self]; exact le_add_self
  refine ⟨?_,?_,fun z hz => (top z hz).trans (mul_le_mul_of_nonneg_right hC hsq)⟩
  · rw [N.record.spatial_quantity]
    obtain ⟨b₁,b₂⟩ := split_le h
    rw [N.record.curvature_quantity] at b₁
    obtain ⟨q,hq⟩ : ∃ q, q = ε + M*(M*ε)^2 := ⟨_,rfl⟩
    have hq₀ : 0 ≤ q := hq ▸ add_nonneg hε (hsq.trans hle)
    rw [← hq] at b₁ b₂ ⊢
    have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
    have hCₜ₀ : 0 ≤ Cₜ := zero_le_one.trans hCₜ
    have hCᵣ₀ : 0 ≤ Cᵣ := zero_le_one.trans hCᵣ
    have hm₀ : 0 ≤ M*ε := mul_nonneg (zero_le_one.trans hM) hε
    have hc : 0 ≤ C₁*q := mul_nonneg hC₁₀ hq₀
    have hx : 0 ≤ Cₜ*(M*ε)^2 := mul_nonneg hCₜ₀ hsq
    obtain ⟨k,hk⟩ : ∃ k, k = Cₜ*(M*ε)^2 + C₁*q + 1080*(Cₗ^2*(M*ε)^2) := ⟨_,rfl⟩
    have hk₀ : 0 ≤ k := hk ▸ by positivity
    have hT : ∀ t ∈ Icc 0 N.record.S, B.leafSize t 2 (B.dt B.pairs) ≤ ENNReal.ofReal k := by
      intro t ht
      have hp := H.parts ht
      refine (Record.normalRate_le hx hc (mul_nonneg (zero_le_one.trans hCₗ) hm₀) ht
        ((B.metricFamily.leafSize_le (fun i => (B.d_smooth B.pairs₀_smooth i).continuousOn)
          one_le_two ht).trans (s₂.trans ((le_add_self.trans le_self_add).trans first)))
        ((B.metricFamily.leafSize_le (fun i => (B.R_smooth i).continuousOn) one_le_two ht).trans
          b₁) hp.1.2.1 hp.2.1.1).trans_eq (congrArg _ ?_)
      rw [hk,mul_pow Cₗ]
    have hd' : ∀ t ∈ Icc 0 N.record.S, B.leafSize t 2 (B.d B.pairs) ≤
        ENNReal.ofReal (Cᵣ*(M*ε)^2 + √2*(C₁*q)) := by
      intro t ht
      refine (N.record.gradient_leaf ht).trans (add_le_ofReal (mul_nonneg hCᵣ₀ hsq)
        (mul_nonneg (Real.sqrt_nonneg 2) hc) ?_ ?_)
      · exact ((le_self_add.trans le_add_self).trans le_self_add).trans (R.remainder_leaf t ht)
      · rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
        exact mul_le_mul_right ((B.metricFamily.leafSize_le (fun i =>
          (B.d_smooth (B.d_smooth N.record.potential_labels) i).continuousOn) one_le_two ht).trans
            b₂) _
    have h₁ : B.mixed ⊤ 2 B.pairs ≤ ENNReal.ofReal (Q.low.CI*ε + k) :=
      Fields.mixed_top_of_leaf fun t ht => Record.spatial_growth hk₀ ht hT
    have hdₙ : 0 ≤ Cᵣ*(M*ε)^2 + √2*(C₁*q) :=
      add_nonneg (mul_nonneg hCᵣ₀ hsq) (mul_nonneg (Real.sqrt_nonneg 2) hc)
    have h₂ : B.mixed ⊤ 2 (B.full B.pairs) ≤
        ENNReal.ofReal (Cᵣ*(M*ε)^2 + √2*(C₁*q) + k) :=
      Fields.mixed_top_of_leaf fun t ht => (full_leaf B B.pairs_smooth ht).trans
        (add_le_ofReal hdₙ hk₀ (hd' t ht) (hT t ht))
    refine (add_le_ofReal (add_nonneg (mul_nonneg (zero_le_one.trans hCI) hε) hk₀)
      (add_nonneg hdₙ hk₀) h₁ h₂).trans (ENNReal.ofReal_le_ofReal ?_)
    exact spatial_cost (zero_le_one.trans hCI) hCₜ₀ hCᵣ₀ hC₁₀ hk
      (Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩) hq₀
        (hq ▸ le_add_of_nonneg_right (hsq.trans hle)) (hq ▸ hle.trans (le_add_of_nonneg_left hε))
  · rw [N.record.temporal_quantity]
    refine (temporal_sum (mul_nonneg (by linarith) hsq) (mul_nonneg (by linarith)
      (hsq.trans hle)) s₂ s₃ first second).trans (ENNReal.ofReal_le_ofReal ?_)
    have e₁ := mul_le_mul_of_nonneg_left hle (zero_le_one.trans hCₜ)
    have e₂ := mul_le_mul_of_nonneg_right hC' (hsq.trans hle)
    linarith

end Curvature.NormalRecord
