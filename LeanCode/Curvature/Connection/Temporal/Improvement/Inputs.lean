import Curvature.Connection.Temporal.Improvement.Leaf
import Curvature.Connection.Temporal.Improvement.Spatial
import Curvature.ProductSlab.Sources.LapseInputs
import Curvature.ProductSlab.Sources.LowLeaf
import Curvature.ProductSlab.Sources.Provisional
import Curvature.ProductSlab.Sources.SourceProducts

/-!
# The inputs of the temporal improvement from the reference data

Steps 1 to 3 of `st:a20-temporal-connection:improvement`. The thresholds and the two constants are
chosen after `K₀` and the dyadic radius, before the datum. The leaves have Cartesian chart data and
the array of the rotation coefficients is at most one in `L³`, so the scalar inverse applies with
`σ = 1`. The spatial lemma, the provisional lemma and the source products apply with a common `B`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Connection.Temporal.Improvement

open Bel (ChartPoint)
open GlobalChart (metric)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open Optical.Lapse
open Optical.Lapse.Framed (len len_nonneg)

/-- The low leaf bounds, the lapse bounds and the spatial lemma supply all inputs. The constants do
not depend on the datum. -/
theorem reference_inputs {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (j : ℕ) :
    ∃ d₀ m₀ B C₁ : ℝ, 0 < d₀ ∧ 0 < m₀ ∧ m₀ ≤ 1 ∧ 1 ≤ B ∧ 1 ≤ C₁ ∧
      ∀ {s M ε d : ℝ} (D : ReferenceData K₀ s M ε d), d ≤ d₀ → M*ε ≤ m₀ →
        (∀ {t : ℝ} (ht : t ∈ Icc 0 s), ∃ γ : ℝ,
          InverseHypotheses cartesian (D.leafBasis ht) (D.leaf_riemannian ht) γ) ∧
        D.SourceInputs B (M*ε) M ∧ D.ProvisionalBounds B (M*ε) M ∧
        (∀ t ∈ Icc 0 s, D.leafSize t 4 D.pairs₀ + D.leafSize t 2 (D.d D.pairs₀) +
          D.leafSize t 3 (D.d D.pairs₀) + D.leafSize t (3/2) (D.d (D.d D.pairs₀)) +
            (⨆ x, ENNReal.ofReal (len D.pairs₀ (t,x))) ≤ ENNReal.ofReal (C₁*(M*ε)^2)) ∧
        D.mixed 2 ⊤ D.pairs₀ ≤ ENNReal.ofReal (C₁*(M*ε)^2) := by
  obtain ⟨L,hL,low⟩ := ReferenceData.low_leaf
  obtain ⟨dₙ,mₙ,N₁,Kₗ,N,γ,β,hdₙ,hmₙ,hN,hK,hT,lap⟩ := lapse_inputs hK₀ j
  have hR : (1:ℝ) ≤ max 2 (2^j) := one_le_two.trans (le_max_left _ _)
  obtain ⟨C₁,hC₁,spatial⟩ := spatial_connection (B₀ := L + 2*N₁) (by linarith) hK hR
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨dₙ,min 1 (min mₙ L⁻¹),L + 2*N₁ + C₁,C₁,hdₙ,
    lt_min one_pos (lt_min hmₙ (inv_pos.mpr hL₀)),min_le_left _ _,by linarith,hC₁,?_⟩
  intro s M ε d D hd hm
  obtain ⟨m,hme⟩ : ∃ m, m = M*ε := ⟨_,rfl⟩
  have hm₁ : m ≤ 1 := hme ▸ hm.trans (min_le_left _ _)
  have hm₂ : M*ε ≤ mₙ := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₃ : L*m ≤ 1 := by
    have h : m ≤ L⁻¹ := hme ▸ hm.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h hL₀.le).trans_eq (mul_inv_cancel₀ hL₀.ne')
  have hm₀ : 0 ≤ m := hme ▸ D.size_pos.le
  obtain ⟨chart,hn,ha⟩ := lap D hd hm₂
  have hc : ∀ t ∈ Icc 0 s, Comparable (D.leafMetric t) 2 := fun t ht => by
    have h := (chart ht).comparable
    rwa [cartesian_metric] at h
  have hl {t : ℝ} (ht : t ∈ Icc 0 s) := low D (hme ▸ hm₁) hc ht
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := D.parts
  have hseven := D.seven
  rw [← hme] at ha hl p₁ p₂ p₃ p₄ p₅ hseven ⊢
  have up {a b : ℝ} (hab : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b :=
    ENNReal.ofReal_le_ofReal hab
  have hLm : 0 ≤ L*m := mul_nonneg hL₀.le hm₀
  have hNm : 0 ≤ N₁*m := mul_nonneg (by linarith) hm₀
  have hCm : 0 ≤ C₁*m := mul_nonneg (by linarith) hm₀
  have hB₀ : (L + 2*N₁)*m = L*m + 2*(N₁*m) := by ring
  have hB : (L + 2*N₁ + C₁)*m = L*m + 2*(N₁*m) + C₁*m := by ring
  have hA : BorelArray s D.pairs := .of_continuous fun i => (D.pairs_smooth i).continuousOn
  have ha' : BorelArray s D.a := .of_continuous fun i => (D.a_smooth i).continuousOn
  have cA (i) : ContinuousOn (D.pairs i) (slab s) := (D.pairs_smooth i).continuousOn
  have cA₀ (i) : ContinuousOn (D.pairs₀ i) (slab s) := (D.pairs₀_smooth i).continuousOn
  -- the leaf bounds
  have hX {t : ℝ} (ht : t ∈ Icc 0 s) {z : ℝ≥0∞} (h₂ : 2 ≤ z) (h₆ : z ≤ 6) :
      D.leafSize t z D.X ≤ ENNReal.ofReal ((L + 2*N₁)*m) :=
    (Fields.leafSize_elim hA ha' ht (one_le_two.trans h₂)).trans ((add_le_ofReal hLm hNm
      ((hl ht).1 z ⟨h₂,h₆⟩) ((ha t ht).1 z h₂)).trans (up (by linarith)))
  have hAA {t : ℝ} (ht : t ∈ Icc 0 s) {z : ℝ≥0∞} (h₄ : 4 ≤ z) (h₆ : z ≤ 6) :
      D.leafSize t z D.AA ≤ ENNReal.ofReal ((L + 2*N₁)*m) :=
    ((hl ht).2.1 z ⟨h₄,h₆⟩).trans (up (by linarith))
  have hD {t : ℝ} (ht : t ∈ Icc 0 s) : D.leafSize t 2 D.D ≤ ENNReal.ofReal ((L + 2*N₁)*m) :=
    (hl ht).2.2.1.trans (up (by linarith))
  obtain ⟨s₁,-,s₃⟩ := spatial N γ β hT D.toLocalProduct hm₀ hm₁ (fun ht => ⟨cartesian,chart ht⟩)
    fun t ht => ⟨hD ht,hX ht le_rfl (by norm_num),hAA ht le_rfl (by norm_num),
      hAA ht (by norm_num) le_rfl⟩
  -- the improved bounds are provisional bounds
  have hq : C₁*m^2 ≤ (L + 2*N₁ + C₁)*m := by
    have h : C₁*m^2 = C₁*m*m := by ring
    have h' : C₁*m*m ≤ C₁*m := mul_le_of_le_one_right hCm hm₁
    linarith
  have hfour : D.mixed ⊤ 4 D.pairs₀ ≤ ENNReal.ofReal ((L + 2*N₁ + C₁)*m) :=
    Fields.mixed_top_of_leaf fun t ht => (le_self_add.trans (le_self_add.trans (le_self_add.trans
      le_self_add))).trans ((s₁ t ht).trans (up hq))
  have hthree : D.mixed ⊤ 3 (D.d D.pairs₀) ≤ ENNReal.ofReal ((L + 2*N₁ + C₁)*m) :=
    Fields.mixed_top_of_leaf fun t ht => (le_add_self.trans (le_self_add.trans
      le_self_add)).trans ((s₁ t ht).trans (up hq))
  have hsup : ∀ z ∈ slab s, len D.pairs₀ z ≤ (L + 2*N₁ + C₁)*m := by
    rintro ⟨t,x⟩ hz
    refine (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp ?_
    exact (le_iSup (fun x => ENNReal.ofReal (len D.pairs₀ (t,x))) x).trans
      (le_add_self.trans ((s₁ t hz.1).trans (up hq)))
  have P : D.ProvisionalBounds (L + 2*N₁ + C₁) m M := {
    lapse := hn
    six := Fields.mixed_top_of_leaf fun t ht =>
      ((hl ht).1 6 ⟨by norm_num,le_rfl⟩).trans (up (by linarith))
    four := hfour
    sup := hsup
    accel := (add_le_ofReal hNm hNm (Fields.mixed_top_of_leaf fun t ht => (ha t ht).1 3
      (by norm_num)) (Fields.mixed_top_of_leaf fun t ht => (ha t ht).1 7 (by norm_num))).trans
        (up (by linarith))
    seven := hseven
    d_spatial := D.d_pairs_le.trans p₂
    d_temporal := p₄
    finite := p₅.trans_lt ENNReal.ofReal_lt_top }
  refine ⟨fun {t} ht => ⟨γ,?_,hT.margin_le,(chart ht).flux_le,?_⟩,?_,P,s₁,s₃⟩
  · exact (chart ht).comparable
  · rw [show (D.leafBasis ht).rotationSize (D.leaf_riemannian ht) =
      fun x => len D.rotationArray (t,x) from funext (D.leafBasis_rotationSize ht),
      ← D.leaf_volume ht]
    have h := (hl ht).2.2.2.2
    exact ((le_add_self.trans le_self_add).trans h).trans ((up hm₃).trans_eq ENNReal.ofReal_one)
  · have hseven₀ : D.mixed 2 7 D.pairs₀ ≤ ENNReal.ofReal ((L + 2*N₁ + C₁)*m) :=
      (Fields.mixed_two_top D.time 7 _).trans (P.temporal (by norm_num))
    have hM : 1 ≤ M := D.one_le_M
    have hmM : m ≤ M*m := le_mul_of_one_le_left hm₀ hM
    exact {
      lapse := hn
      X_two := Fields.mixed_top_of_leaf fun t ht =>
        (hX ht le_rfl (by norm_num)).trans (up (by linarith))
      X_three := Fields.mixed_top_of_leaf fun t ht =>
        (hX ht (by norm_num) (by norm_num)).trans (up (by linarith))
      AA_four := Fields.mixed_top_of_leaf fun t ht =>
        (hAA ht le_rfl (by norm_num)).trans (up (by linarith))
      AA_six := Fields.mixed_top_of_leaf fun t ht =>
        (hAA ht (by norm_num) le_rfl).trans (up (by linarith))
      AA_seven := by
        have h := D.metricFamily.mixed_pair (W := D.AA) (h := 2) (z := 7) cA cA₀ zero_le_one
          zero_le_one (by norm_num) one_le_two fun y _ =>
            (Fields.len_elim y).trans_eq (by rw [one_mul,one_mul])
        rw [ENNReal.ofReal_one,one_mul,one_mul] at h
        refine h.trans ((add_le_ofReal (by linarith) (by linarith) hseven hseven₀).trans (up ?_))
        have hb : 1 ≤ L + 2*N₁ + C₁ := by linarith
        have h₁ : M*m ≤ (L + 2*N₁ + C₁)*(M*m) := le_mul_of_one_le_left (hm₀.trans hmM) hb
        have h₂ : (L + 2*N₁ + C₁)*m ≤ (L + 2*N₁ + C₁)*(M*m) :=
          mul_le_mul_of_nonneg_left hmM (by linarith)
        linarith
      rate := p₅
      D_two := Fields.mixed_top_of_leaf fun t ht => (hD ht).trans (up (by linarith))
      d_temporal := hthree
      lapse_rate := (add_le_ofReal hNm hNm
        (Fields.mixed_top_of_leaf fun t ht => le_self_add.trans (ha t ht).2)
        (Fields.mixed_top_of_leaf fun t ht => le_add_self.trans (ha t ht).2)).trans
          (up (by linarith)) }

end Curvature.Connection.Temporal.Improvement
