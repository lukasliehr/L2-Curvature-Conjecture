import Curvature.Connection.Temporal.Improvement.Source

/-!
# Spatial improvement of the temporal connection

Lemma `st:fd158-1:spatial`. On every leaf `|ΔA₀| ≤ |X| W` with `W = 12960 (|D| + |𝒜|²)`, which has
an `L²` norm of size `m`. The Hessian lemma for product sources then bounds the leaf norms of `A₀`
by `m²`. The constant is chosen after `B`, `K_ℓ` and `R_*`, before the admissible family, the
tolerances, the product, its charts and `m`. Both caps and `m = 0` are included.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Framed (len len_continuous len_nonneg slice_smooth)
open Harmonic (X volumeMeasure)
open LeafHessian (HessianData Tolerances)
open ProductSlab.ProductSource (hessians size slope smooth_hessians)
open Strategy (Pair)

local notation "S" => 𝓘(ℝ,X)

/-- The factor of the leaf bound before the uniform constant of the Hessian lemma. -/
private theorem spatial_cost {C B₀ m : ℝ} (hC : 0 ≤ C) (hB : 1 ≤ B₀) (hm : 0 ≤ m) (hm₁ : m ≤ 1) :
    C*6 * ((B₀*m + B₀*m) * (12960 * (B₀*m + B₀*m*(B₀*m)))) ≤
      C*6 * (2*B₀ * (12960 * (B₀ + B₀^2))) * m^2 := by
  have hB₀ : 0 ≤ B₀ := zero_le_one.trans hB
  have h₁ : B₀*m + B₀*m*(B₀*m) ≤ (B₀ + B₀^2)*m := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg B₀) hm) (sub_nonneg.mpr hm₁)]
  calc _ ≤ C*6 * ((B₀*m + B₀*m) * (12960 * ((B₀ + B₀^2)*m))) := by gcongr
    _ = _ := by ring

/-- The leaf bound of `st:fd158-1:spatial`. -/
theorem temporal_leaf_sum {B₀ Kₗ R : ℝ} (hB : 1 ≤ B₀) (hK : 1 ≤ Kₗ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ → ℝ) (γ β : ℝ), Tolerances N γ β →
      ∀ {s m : ℝ} (D : LocalProduct s), 0 ≤ m → m ≤ 1 → ∀ {t : ℝ} (ht : t ∈ Icc 0 s)
        (z : Diffeomorph S S X X ∞),
        HessianData z (D.leafBasis ht) (D.leaf_riemannian ht) R Kₗ γ β →
        D.leafSize t 2 D.D ≤ ENNReal.ofReal (B₀*m) → D.leafSize t 2 D.X ≤ ENNReal.ofReal (B₀*m) →
        D.leafSize t 4 D.AA ≤ ENNReal.ofReal (B₀*m) → D.leafSize t 6 D.AA ≤ ENNReal.ofReal (B₀*m) →
          D.leafSize t 4 D.pairs₀ + D.leafSize t 2 (D.d D.pairs₀) + D.leafSize t 3 (D.d D.pairs₀) +
            D.leafSize t (3/2) (D.d (D.d D.pairs₀)) + (⨆ x, ENNReal.ofReal (len D.pairs₀ (t,x))) ≤
              ENNReal.ofReal (C*m^2) := by
  obtain ⟨C,hC,h⟩ := smooth_hessians hR hK
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB₀ : 0 ≤ B₀ := zero_le_one.trans hB
  refine ⟨C*6 * (2*B₀ * (12960 * (B₀ + B₀^2))),?_,?_⟩
  · have h₁ : 1 ≤ 12960 * (B₀ + B₀^2) := by nlinarith [sq_nonneg B₀]
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_mul_of_one_le_of_one_le (by linarith) h₁)
  intro N γ β hT s m D hm hm₁ t ht z hd h₂ hX h₄ h₆
  have ha : 0 ≤ B₀*m := mul_nonneg hB₀ hm
  let μ := volumeMeasure (D.leaf_riemannian ht)
  let Y : X → ℝ := fun x => 12960 * (len D.D (t,x) + len D.AA (t,x) * len D.AA (t,x))
  have hY : NormBound μ 2 Y (12960 * (B₀*m + B₀*m*(B₀*m))) :=
    ((D.leafNorm_bound ht D.D_smooth ha h₂).add ((D.leafNorm_bound ht D.AA_smooth ha h₄).mul
      (D.leafNorm_bound ht D.AA_smooth ha h₄) holder_four_four) one_le_two).scale (by norm_num)
  -- the leaf norms of slab arrays
  have hl {ι : Type} [Fintype ι] (W : ι → ChartPoint → ℝ) (p : ℝ≥0∞) :
      eLpNorm (fun x => len W (t,x)) p μ = D.leafSize t p W := by
    rw [Fields.leafSize,D.leaf_volume ht]
    rfl
  have hs {ι : Type} [Fintype ι] {W : ι → ChartPoint → ℝ}
      (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (slab s)) :
      slope (D.leaf_riemannian ht) (fun i y => W i (t,y)) = fun x => len (D.d W) (t,x) :=
    funext (D.slope_len hW ht)
  have hh : hessians (D.leafBasis ht) (fun a y => D.pairs₀ a (t,y)) =
      fun x => len (D.d (D.d D.pairs₀)) (t,x) := funext (D.ordered_second_len D.pairs₀_smooth ht)
  have hdX : D.leafSize t 2 (D.d D.X) ≤ ENNReal.ofReal (B₀*m) :=
    (Fields.leafSize_mono ht fun y hy => D.d_X_le hy).trans h₂
  have hP : eLpNorm (size fun a y => D.X a (t,y)) 2 μ +
      eLpNorm (slope (D.leaf_riemannian ht) fun a y => D.X a (t,y)) 2 μ ≤
        ENNReal.ofReal (B₀*m + B₀*m) := by
    rw [hs D.X_smooth]
    exact add_le_ofReal ha ha ((hl D.X 2).trans_le hX) ((hl (D.d D.X) 2).trans_le hdX)
  have u₆ : MemLp (size fun a y => D.pairs₀ a (t,y)) 6 μ :=
    ⟨(len_continuous D.pairs₀_smooth ht).aestronglyMeasurable,(hl D.pairs₀ 6).trans_lt
      (((Fields.leafSize_mono ht fun y _ => D.temporal_le_AA y).trans h₆).trans_lt
        ENNReal.ofReal_lt_top)⟩
  have u₂ : MemLp (slope (D.leaf_riemannian ht) fun a y => D.pairs₀ a (t,y)) 2 μ := by
    rw [hs D.pairs₀_smooth]
    exact ⟨(len_continuous (D.d_smooth D.pairs₀_smooth) ht).aestronglyMeasurable,
      (hl (D.d D.pairs₀) 2).trans_lt (((Fields.leafSize_mono ht fun y _ =>
        D.d_temporal_le_D y).trans h₂).trans_lt ENNReal.ofReal_lt_top)⟩
  -- the pointwise source
  have hf (x : X) : size (fun a => Harmonic.laplacian (D.leaf_riemannian ht)
      fun y => D.pairs₀ a (t,y)) x ≤ size (fun a y => D.X a (t,y)) x * Y x := by
    have hz : ((t,x) : ChartPoint) ∈ slab s := ⟨ht,mem_univ x⟩
    have e₁ : size (fun a => Harmonic.laplacian (D.leaf_riemannian ht)
        fun y => D.pairs₀ a (t,y)) x = len (fun a : Pair => D.lap (D.pairs₀ a)) (t,x) :=
      congrArg DivCurl.arrayNorm (funext fun a => D.laplacian_lap (D.pairs₀_smooth a) ht x)
    have e₂ := D.temporal_laplacian_le D.maximal D.vacuum D.coulomb hz
    have e₃ := mul_le_mul_of_nonneg_right (D.X_le hz) (len_nonneg D.AA (t,x))
    have e₄ := mul_le_mul_of_nonneg_left (add_le_add_right e₃ (len D.D (t,x)))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 12960) (len_nonneg D.X (t,x)))
    rw [e₁]
    refine (e₂.trans e₄).trans_eq ?_
    change _ = len D.X (t,x) * (12960 * (len D.D (t,x) + len D.AA (t,x) * len D.AA (t,x)))
    ring
  have H := h N γ β hT X (D.leafMetric t) (D.leaf_riemannian ht) z (D.leafBasis ht) hd Pair
    ((Fin 3 × Pair) ⊕ Fin 3) (fun a y => D.pairs₀ a (t,y)) (fun a y => D.X a (t,y)) Y
    (fun a => contMDiff_iff_contDiff.mpr (slice_smooth (D.pairs₀_smooth a) ht))
    (fun a => contMDiff_iff_contDiff.mpr (slice_smooth (D.X_smooth a) ht))
    (fun x => mul_nonneg (by norm_num) (add_nonneg (len_nonneg _ _)
      (mul_nonneg (len_nonneg _ _) (len_nonneg _ _))))
    u₆ u₂ ⟨hY.meas,hY.le.trans_lt ENNReal.ofReal_lt_top⟩ (hP.trans_lt ENNReal.ofReal_lt_top) hf
  rw [hs D.pairs₀_smooth,hh] at H
  have hc : (Fintype.card Pair : ℝ) = 6 := by
    exact_mod_cast (by decide : Fintype.card Pair = 6)
  rw [hc] at H
  have H₁ : D.leafSize t 4 D.pairs₀ + D.leafSize t 6 D.pairs₀ +
      (⨆ x, ENNReal.ofReal (len D.pairs₀ (t,x))) + D.leafSize t 2 (D.d D.pairs₀) +
      D.leafSize t 3 (D.d D.pairs₀) + D.leafSize t (3/2) (D.d (D.d D.pairs₀)) ≤
        ENNReal.ofReal (C*6 * ((B₀*m + B₀*m) * (12960 * (B₀*m + B₀*m*(B₀*m))))) := by
    rw [← hl D.pairs₀,← hl D.pairs₀,← hl (D.d D.pairs₀),← hl (D.d D.pairs₀),
      ← hl (D.d (D.d D.pairs₀)),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (add_nonneg ha ha)]
    exact H.trans (mul_le_mul_right (mul_le_mul' hP hY.le) _)
  refine (le_trans ?_ H₁).trans (ENNReal.ofReal_le_ofReal (spatial_cost hC₀ hB hm hm₁))
  refine (le_self_add (b := D.leafSize t 6 D.pairs₀)).trans_eq ?_
  ring

/-- **Lemma** `st:fd158-1:spatial`. For a dyadic radius take `R = 2^j`. On every leaf any global
chart may be used. The last bounds are the essential time suprema of the five terms, the one of the
pointwise supremum in both readings, and the norm `‖A₀‖_{2,∞}`. -/
theorem spatial_connection {B₀ Kₗ R : ℝ} (hB : 1 ≤ B₀) (hK : 1 ≤ Kₗ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ → ℝ) (γ β : ℝ), Tolerances N γ β →
      ∀ {s m : ℝ} (D : LocalProduct s), 0 ≤ m → m ≤ 1 →
        (∀ {t : ℝ} (ht : t ∈ Icc 0 s), ∃ z : Diffeomorph S S X X ∞,
          HessianData z (D.leafBasis ht) (D.leaf_riemannian ht) R Kₗ γ β) →
        (∀ t ∈ Icc 0 s, D.leafSize t 2 D.D ≤ ENNReal.ofReal (B₀*m) ∧
          D.leafSize t 2 D.X ≤ ENNReal.ofReal (B₀*m) ∧
          D.leafSize t 4 D.AA ≤ ENNReal.ofReal (B₀*m) ∧
          D.leafSize t 6 D.AA ≤ ENNReal.ofReal (B₀*m)) →
        (∀ t ∈ Icc 0 s, D.leafSize t 4 D.pairs₀ + D.leafSize t 2 (D.d D.pairs₀) +
          D.leafSize t 3 (D.d D.pairs₀) + D.leafSize t (3/2) (D.d (D.d D.pairs₀)) +
            (⨆ x, ENNReal.ofReal (len D.pairs₀ (t,x))) ≤ ENNReal.ofReal (C*m^2)) ∧
        (D.mixed ⊤ 4 D.pairs₀ ≤ ENNReal.ofReal (C*m^2) ∧
          D.mixed ⊤ 2 (D.d D.pairs₀) ≤ ENNReal.ofReal (C*m^2) ∧
          D.mixed ⊤ 3 (D.d D.pairs₀) ≤ ENNReal.ofReal (C*m^2) ∧
          D.mixed ⊤ (3/2) (D.d (D.d D.pairs₀)) ≤ ENNReal.ofReal (C*m^2) ∧
          D.mixed ⊤ ⊤ D.pairs₀ ≤ ENNReal.ofReal (C*m^2) ∧
          eLpNorm (fun t => ⨆ x, ENNReal.ofReal (len D.pairs₀ (t,x))) ⊤
            (volume.restrict (Icc 0 s)) ≤ ENNReal.ofReal (C*m^2)) ∧
        D.mixed 2 ⊤ D.pairs₀ ≤ ENNReal.ofReal (C*m^2) := by
  obtain ⟨C,hC,h⟩ := temporal_leaf_sum hB hK hR
  refine ⟨C,hC,?_⟩
  intro N γ β hT s m D hm hm₁ hd hb
  have H (t : ℝ) (ht : t ∈ Icc 0 s) := (hd ht).elim fun z hz =>
    h N γ β hT D hm hm₁ ht z hz (hb t ht).1 (hb t ht).2.1 (hb t ht).2.2.1 (hb t ht).2.2.2
  have hsup (t : ℝ) (ht : t ∈ Icc 0 s) :
      (⨆ x, ENNReal.ofReal (len D.pairs₀ (t,x))) ≤ ENNReal.ofReal (C*m^2) :=
    le_add_self.trans (H t ht)
  have htop : D.mixed ⊤ ⊤ D.pairs₀ ≤ ENNReal.ofReal (C*m^2) :=
    Fields.mixed_top_of_leaf fun t ht => (D.metricFamily.leafSize_top
      (fun a => (D.pairs₀_smooth a).continuousOn) ht).trans_le (hsup t ht)
  refine ⟨H,⟨?_,?_,?_,?_,htop,?_⟩,(Fields.mixed_two_top D.time ⊤ D.pairs₀).trans htop⟩
  · exact Fields.mixed_top_of_leaf fun t ht => (le_self_add.trans (le_self_add.trans
      (le_self_add.trans le_self_add))).trans (H t ht)
  · exact Fields.mixed_top_of_leaf fun t ht => (le_add_self.trans (le_self_add.trans
      (le_self_add.trans le_self_add))).trans (H t ht)
  · exact Fields.mixed_top_of_leaf fun t ht => (le_add_self.trans (le_self_add.trans
      le_self_add)).trans (H t ht)
  · exact Fields.mixed_top_of_leaf fun t ht => (le_add_self.trans le_self_add).trans (H t ht)
  · rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    exact essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono hsup)

end Curvature.Optical.Lapse
