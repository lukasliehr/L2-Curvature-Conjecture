import Curvature.Optical.Lapse.Potential.RemainderPointwise
import Curvature.ProductSlab.Sources.Correction

/-!
# The quadratic curl remainder on the fixed window

Theorem `st:a20-reference-potential:remainder`. On every leaf the coefficient and low potential
bounds give `‖X‖₂ + ‖dX‖₂ ≤ C m` and `‖Y‖₂ ≤ C m` for the factors of `|Δ_g E₀| ≤ |X| Y`. The
Hessian lemma for product sources, applied to the eighteen independent entries of `E₀ = A - curl B`,
gives all leaf norms and the ordinary supremum of size `m²`. Both caps are included.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (sign)
open Framed (len len_continuous len_nonneg slice_smooth)
open Harmonic (X laplacian volumeMeasure)
open ProductSlab.ProductSource (hessians size slope smooth_hessians)
open Recovery.SpatialSource (sourceProducts)
open Strategy (Pair)

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {t a : ℝ}

theorem remainder_smooth (b : Fin 3 × Pair) : ContDiffOn ℝ ∞ (D.remainder b) (slab S) :=
  D.curlError_smooth _ _ _

theorem firstFactor_smooth (b) : ContDiffOn ℝ ∞ (D.firstFactor b) (slab S) := by
  obtain b | b := b
  · exact D.pairs_smooth b
  · exact D.d_smooth D.potentials_smooth b

/-- The leaf norms of the coefficients and of the potential that enter the remainder. -/
structure RemainderInputs (t a : ℝ) : Prop where
  nonneg : 0 ≤ a
  curvature : D.leafNorm t 2 D.R ≤ ENNReal.ofReal a
  d_spatial : D.leafNorm t 2 (D.d D.pairs) ≤ ENNReal.ofReal a
  spatial : ∀ p ∈ Icc (2:ℝ≥0∞) 6, D.leafNorm t p D.pairs ≤ ENNReal.ofReal a
  gradient : D.leafNorm t 2 (D.d D.potentials) ≤ ENNReal.ofReal a
  gradient_six : D.leafNorm t 6 (D.d D.potentials) ≤ ENNReal.ofReal a
  second : D.leafNorm t 2 (D.d (D.d D.potentials)) ≤ ENNReal.ofReal a

variable {D} (H : D.RemainderInputs t a) (ht : t ∈ Icc 0 S)
include H ht

/-- `‖X‖₂ + ‖dX‖₂ ≤ 4a` -/
theorem RemainderInputs.first : D.leafNorm t 2 D.firstFactor + D.leafNorm t 2 (D.d D.firstFactor) ≤
    ENNReal.ofReal (4*a) := by
  have hU := D.d_smooth D.potentials_smooth
  have h₁ := ((D.leafNorm_bound ht D.pairs_smooth H.nonneg (H.spatial 2 ⟨le_rfl,by norm_num⟩)).add
    (D.leafNorm_bound ht hU H.nonneg H.gradient) one_le_two).mono
      (len_continuous D.firstFactor_smooth ht).aestronglyMeasurable fun x =>
        (abs_of_nonneg (len_nonneg _ _)).trans_le (Fields.len_elim (t,x))
  have h₂ := ((D.leafNorm_bound ht (D.d_smooth D.pairs_smooth) H.nonneg H.d_spatial).add
    (D.leafNorm_bound ht (D.d_smooth hU) H.nonneg H.second) one_le_two).mono
      (len_continuous (D.d_smooth D.firstFactor_smooth) ht).aestronglyMeasurable fun x =>
        (abs_of_nonneg (len_nonneg _ _)).trans_le (len_d_elim D.toFields D.pairs
          (D.d D.potentials) (t,x)).1
  rw [D.leafNorm_eq ht, D.leafNorm_eq ht]
  refine (add_le_ofReal h₁.nonneg h₂.nonneg h₁.le h₂.le).trans_eq (congrArg ENNReal.ofReal ?_)
  ring

/-- `‖Y‖₂ ≤ c (4a + a²)` -/
theorem RemainderInputs.second_factor {c : ℝ} (hc : 0 ≤ c) :
    NormBound (volumeMeasure (D.leaf_riemannian ht)) 2 (fun x => c * D.secondFactor (t,x))
      (c * (4*a + a^2)) := by
  have h₄ := D.leafNorm_bound ht D.pairs_smooth H.nonneg (H.spatial 4 ⟨by norm_num,by norm_num⟩)
  have h := (((D.leafNorm_bound ht D.R_smooth H.nonneg H.curvature).add
    ((D.leafNorm_bound ht (D.d_smooth D.pairs_smooth) H.nonneg H.d_spatial).scale
      zero_le_two) one_le_two).add (D.leafNorm_bound ht (D.d_smooth (D.d_smooth
        D.potentials_smooth)) H.nonneg H.second) one_le_two).add
          (h₄.mul h₄ holder_four_four) one_le_two
  have h' := (h.scale hc).weaken (b := c * (4*a + a^2)) (le_of_eq (by ring))
  refine h'.mono (h'.meas.congr (.of_forall fun x => ?_)) fun x => le_of_eq ?_
  · simp only [secondFactor, sq]
  · rw [abs_of_nonneg (mul_nonneg hc (D.secondFactor_nonneg _))]
    simp only [secondFactor, sq]

/-- The remainder lies in `L⁶` and its gradient in `L²` on every leaf. -/
theorem RemainderInputs.classes : D.leafNorm t 6 D.remainder < ⊤ ∧
    D.leafNorm t 2 (D.d D.remainder) < ⊤ := by
  have hU := D.d_smooth D.potentials_smooth
  have h₂ : 0 ≤ √2 := Real.sqrt_nonneg 2
  refine ⟨?_, ?_⟩ <;> rw [D.leafNorm_eq ht]
  · exact (((D.leafNorm_bound ht D.pairs_smooth H.nonneg (H.spatial 6 ⟨by norm_num,le_rfl⟩)).add
      ((D.leafNorm_bound ht hU H.nonneg H.gradient_six).scale h₂) (by norm_num)).bound fun x =>
        (abs_of_nonneg (len_nonneg _ _)).trans_le (D.remainder_len (t,x))).trans_lt
          ENNReal.ofReal_lt_top
  · exact (((D.leafNorm_bound ht (D.d_smooth D.pairs_smooth) H.nonneg H.d_spatial).add
      ((D.leafNorm_bound ht (D.d_smooth hU) H.nonneg H.second).scale h₂) one_le_two).bound fun x =>
        (abs_of_nonneg (len_nonneg _ _)).trans_le (D.remainder_gradient ⟨ht,mem_univ x⟩)).trans_lt
          ENNReal.ofReal_lt_top

end PotentialData

/-- The sum of the four finite norms and the supremum of the remainder on one leaf. -/
theorem remainder_leaf (P : PotentialParameters) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m : ℝ} (D : PotentialData P S m) {t a : ℝ}, t ∈ Icc 0 S → D.RemainderInputs t a →
      D.leafNorm t 6 D.remainder + (⨆ x, ENNReal.ofReal (len D.remainder (t,x))) +
          D.leafNorm t 2 (D.d D.remainder) + D.leafNorm t 3 (D.d D.remainder) +
            D.leafNorm t (3/2) (D.d (D.d D.remainder)) ≤
        ENNReal.ofReal (C * (4*a * (4*a + a^2))) := by
  obtain ⟨C, hC, h⟩ := smooth_hessians P.one_le_R P.one_le_K
  obtain ⟨c, hc, hs⟩ := remainder_source
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hn : (1:ℝ) ≤ Fintype.card (Fin 3 × Pair) := by
    exact_mod_cast (by decide : 1 ≤ Fintype.card (Fin 3 × Pair))
  refine ⟨C * Fintype.card (Fin 3 × Pair) * c, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hn) hc, fun {S m} D {t a} ht H => ?_⟩
  have hU := D.remainder_smooth
  have hV := D.firstFactor_smooth
  have hY := H.second_factor ht hc₀
  have hP := H.first ht
  obtain ⟨u₆, u₂⟩ := H.classes ht
  have hl {W : Fin 3 × Pair → ChartPoint → ℝ} (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (slab S)) :
      slope (D.leaf_riemannian ht) (fun i y => W i (t,y)) = fun x => len (D.d W) (t,x) :=
    funext (D.slope_len hW ht)
  have hl' : slope (D.leaf_riemannian ht) (fun i y => D.firstFactor i (t,y)) =
      fun x => len (D.d D.firstFactor) (t,x) := funext (D.slope_len hV ht)
  have hh : hessians (D.leafBasis ht) (fun b y => D.remainder b (t,y)) =
      fun x => len (D.d (D.d D.remainder)) (t,x) := funext (D.ordered_second_len hU ht)
  rw [D.leafNorm_eq ht, D.leafNorm_eq ht] at hP
  have H₁ := h P.N P.γ P.β P.tolerances X (D.leafMetric t) (D.leaf_riemannian ht) cartesian
    (D.leafBasis ht) (D.charts ht) (Fin 3 × Pair) ((Fin 3 × Pair) ⊕ (Fin 3 × Fin 3 × Pair))
    (fun b y => D.remainder b (t,y)) (fun b y => D.firstFactor b (t,y))
    (fun x => c * D.secondFactor (t,x))
    (fun b => contMDiff_iff_contDiff.mpr (slice_smooth (hU b) ht))
    (fun b => contMDiff_iff_contDiff.mpr (slice_smooth (hV b) ht))
    (fun x => mul_nonneg hc₀ (D.secondFactor_nonneg _))
    ⟨(len_continuous hU ht).aestronglyMeasurable, (D.leafNorm_eq ht _).symm.trans_lt u₆⟩
    (by
      rw [hl hU]
      exact ⟨(len_continuous (D.d_smooth hU) ht).aestronglyMeasurable,
        (D.leafNorm_eq ht _).symm.trans_lt u₂⟩)
    ⟨hY.meas, hY.le.trans_lt ENNReal.ofReal_lt_top⟩
    (by
      rw [hl']
      exact hP.trans_lt ENNReal.ofReal_lt_top)
    (fun x => by
      refine (le_of_eq ?_).trans (hs D (t,x) ⟨ht,mem_univ x⟩)
      exact congrArg DivCurl.arrayNorm (funext fun b => D.lap_leaf (hU b) ht x))
  rw [hl hU, hh, hl'] at H₁
  simp only [D.leafNorm_eq ht]
  refine le_trans ?_ (H₁.trans ((mul_le_mul_right (mul_le_mul' hP hY.le) _).trans_eq ?_))
  · refine le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left (add_le_add_left
      (add_le_add_left (le_add_self (a := eLpNorm (size fun b y => D.remainder b (t,y)) 6 _)
        (b := eLpNorm (size fun b y => D.remainder b (t,y)) 4 _)) _) _) _) _)
    rfl
  · have ha := H.nonneg
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)

/-- The coefficient lemma and the low potential theorem give all inputs with a size `C m`. -/
theorem remainder_inputs (P : PotentialParameters) : ∃ m₀ C : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧ 1 ≤ C ∧
    ∀ {S m : ℝ} (D : PotentialData P S m), m ≤ m₀ → ∀ t ∈ Icc 0 S, D.RemainderInputs t (C*m) := by
  obtain ⟨C₀, h₀, hC⟩ := coefficient_bounds P
  obtain ⟨m₀, C₁, hm₀, hm₁, h₁, hL⟩ := low_potential P
  refine ⟨m₀, C₀ + C₁, hm₀, hm₁, by linarith, fun {S m} D hm t ht => ?_⟩
  have hs := D.size.le
  have b₀ : ENNReal.ofReal (C₀*m) ≤ ENNReal.ofReal ((C₀ + C₁)*m) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have b₁ : ENNReal.ofReal (C₁*m) ≤ ENNReal.ofReal ((C₀ + C₁)*m) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have h (p : ℝ≥0∞) (hp : p ∈ Icc (2:ℝ≥0∞) 6) := split_le (split_le ((hC D (hm.trans hm₁) t ht
    p hp).trans b₀)).1
  have k := split_le (split_le (split_le (h 2 ⟨le_rfl,by norm_num⟩).1).1).1
  obtain ⟨l₁, l₂⟩ := split_le (split_le (((hL D hm).leaf t ht).trans b₁)).1
  have l₃ := split_le (split_le (split_le (split_le l₂).1).1).1
  exact ⟨by nlinarith, k.1, k.2, fun p hp => (h p hp).2, l₃.1, (split_le l₁).2, l₃.2⟩

/-- The conclusions of the remainder theorem for one datum with the constant `C`. -/
structure CurlRemainder {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) (C : ℝ) :
    Prop where
  /-- The Laplacian on every leaf is the lowered value of the contractions of
  `st:a25-spatial-recovery:identity` at the arrays with mixed internal indices. -/
  source : ∀ (t : ℝ) (ht : t ∈ Icc 0 S) (x : X) (i : Fin 3) (α β : Fin 4),
    laplacian (D.leaf_riemannian ht) (fun y => D.curlError i α β (t,y)) x =
      sign α * Recovery.SpatialSource.Values.source (i,α,β) (D.sourceValues D.mixedPotential (t,x))
  /-- The mixed norms, with the sum norm of `L² ∩ L³` on each leaf. -/
  mixed : D.mixed ⊤ 6 D.remainder +
      eLpNorm (fun t => D.leafNorm t 2 (D.d D.remainder) + D.leafNorm t 3 (D.d D.remainder)) ⊤
        (volume.restrict (Icc 0 S)) + D.mixed ⊤ (3/2) (D.d (D.d D.remainder)) ≤
    ENNReal.ofReal (C*m^2)
  /-- The same sum on every leaf, caps included. -/
  leaf : ∀ t ∈ Icc 0 S, D.leafNorm t 6 D.remainder + (D.leafNorm t 2 (D.d D.remainder) +
    D.leafNorm t 3 (D.d D.remainder)) + D.leafNorm t (3/2) (D.d (D.d D.remainder)) ≤
      ENNReal.ofReal (C*m^2)
  pointwise : ∀ z ∈ slab S, len D.remainder z ≤ C*m^2
  /-- The supremum of `|dA|` is finite. -/
  bounded : ∃ K : ℝ, ∀ z ∈ slab S, len (D.d D.pairs) z ≤ K

/-- **Theorem** `st:a20-reference-potential:remainder`. The source is a linear map, fixed before all
parameters, of the products of the five types `𝐑 dB`, `dA dB`, `A d²B`, `A² dB` and `A dA`. The
threshold and the constant depend only on the fixed parameters. The sizes `m = Mε` with `M ≥ 1` and
`0 < ε ≤ 1` are all `0 < m ≤ m₁`. -/
theorem curl_remainder : ∃ Φ : (_ → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ,
    (∀ v, (fun a => Recovery.SpatialSource.Values.source a v) = Φ (sourceProducts v)) ∧
    ∀ P : PotentialParameters, ∃ m₁ C : ℝ, 0 < m₁ ∧ m₁ ≤ 1 ∧ 1 ≤ C ∧
      ∀ {S m : ℝ} (D : PotentialData P S m), m ≤ m₁ → CurlRemainder D C := by
  obtain ⟨Φ, hΦ⟩ := Recovery.SpatialSource.Values.exists_source
  refine ⟨Φ, hΦ, fun P => ?_⟩
  obtain ⟨m₀, B, hm₀, hm₁, hB, hI⟩ := remainder_inputs P
  obtain ⟨C₂, h₂, hE⟩ := remainder_leaf P
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hc₂ : 0 ≤ C₂ := zero_le_one.trans h₂
  have hq : 1 ≤ 4*B * (4*B + B^2) := one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith)
  have hA : 1 ≤ C₂ * (4*B * (4*B + B^2)) := one_le_mul_of_one_le_of_one_le h₂ hq
  refine ⟨m₀, 3 * (C₂ * (4*B * (4*B + B^2))), hm₀, hm₁, by linarith, fun {S m} D hm => ?_⟩
  have hs := D.size.le
  have hc : C₂ * (4*(B*m) * (4*(B*m) + (B*m)^2)) ≤ C₂ * (4*B * (4*B + B^2)) * m^2 := by
    have h : (B*m)^2 ≤ B^2*m := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg B) hs) (sub_nonneg.mpr (hm.trans hm₁))]
    calc _ ≤ C₂ * (4*(B*m) * (4*(B*m) + B^2*m)) := by gcongr
      _ = _ := by ring
  have h (t : ℝ) (ht : t ∈ Icc 0 S) :=
    (hE D ht (hI D hm t ht)).trans (ENNReal.ofReal_le_ofReal hc)
  have hm₂ : 0 ≤ C₂ * (4*B * (4*B + B^2)) * m^2 := by positivity
  have hw : C₂ * (4*B * (4*B + B^2)) * m^2 ≤ 3 * (C₂ * (4*B * (4*B + B^2))) * m^2 := by linarith
  have e : ENNReal.ofReal (3 * (C₂ * (4*B * (4*B + B^2))) * m^2) =
      ENNReal.ofReal (C₂ * (4*B * (4*B + B^2)) * m^2) +
        ENNReal.ofReal (C₂ * (4*B * (4*B + B^2)) * m^2) +
          ENNReal.ofReal (C₂ * (4*B * (4*B + B^2)) * m^2) := by
    rw [← ENNReal.ofReal_add hm₂ hm₂, ← ENNReal.ofReal_add (add_nonneg hm₂ hm₂) hm₂]
    exact congrArg ENNReal.ofReal (by ring)
  refine ⟨fun t ht => D.laplacian_curlError ht, ?_, fun t ht => ?_, fun z hz => ?_,
    D.derivative_bounded⟩
  · rw [e]
    refine add_le_add (add_le_add (Fields.mixed_top_of_leaf fun t ht => ?_) ?_)
      (Fields.mixed_top_of_leaf fun t ht => ?_)
    · exact (split_le (split_le (split_le (split_le (h t ht)).1).1).1).1
    · rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
      refine essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
      refine le_trans ?_ (split_le (h t ht)).1
      exact add_le_add_left le_add_self _
    · exact (split_le (h t ht)).2
  · refine le_trans ?_ ((h t ht).trans (ENNReal.ofReal_le_ofReal hw))
    refine add_le_add_left ?_ _
    rw [← add_assoc]
    exact add_le_add_left (add_le_add_left le_self_add _) _
  · have h₁ := (le_iSup (fun x => ENNReal.ofReal (len D.remainder (z.1,x))) z.2).trans
      (split_le (split_le (split_le (split_le (h z.1 hz.1)).1).1).1).2
    exact ((ENNReal.ofReal_le_ofReal_iff hm₂).mp h₁).trans hw

end Curvature.Optical.Lapse
