import Curvature.LeafHessian.Result
import Curvature.LeafInverse.Sobolev.Result
import Curvature.ProductSlab.ArraySix
import Curvature.ProductSlab.Hessians.ArrayLength
import Curvature.ProductSlab.Hessians.ChartEnergy
import Curvature.ReferenceLapse.Low.Potential
import Curvature.Strategy.Schematic

/-!
# Energy, supremum and ordered Hessian for a product source

Lemma `st:fd154-3:smooth-hessians`. The source of one entry is bounded by `|X| Y`, which Hölder's
inequality places in three exponents. The chart energy, the pointwise bound for product sources, the
first Hessian estimate and the Sobolev inequality for the frame derivatives bound the entry. The
length of an array is at most the sum of its entries, which gives the factor `N`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab.ProductSource

open DivCurl (arrayNorm arrayNorm_nonneg)
open GlobalChart (metric)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (HessianData Tolerances along along_le along_smooth classical_differential
  hessianCost hessianCost_ge_one laplacian_continuous length_along length_continuous
  length_differential ofReal_three_halves second second_continuous second_eq second_nonneg)
open LeafInverse (Frame gain_values gradientExponents leafCost leafCost_ge_one sobolev_leaf)
open MetricWeights (Comparable)
open ReferenceLapse (Length N potential_abs potentialFactor)
open Sobolev (S₃ S₃_pos)
open Strategy (entry_le_norm norm_le_sum)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- The factor of the product source. -/
def sourceFactor : ℝ := max 1 (S₃ * 2^(3/2:ℝ))

theorem one_le_sourceFactor : 1 ≤ sourceFactor := le_max_left _ _

section Entry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}
    {hg : IsRiemannian I g} (z : Diffeomorph I I M X ∞) {u h d Y f : M → ℝ}

local notation "ν" => volumeMeasure hg

/-- The product source in the exponents between `1` and `3/2`. -/
theorem source_norm (hc : Comparable (metric g z) 2) (H : Length hg h d) (mh : MemLp h 2 ν)
    (mY : AEStronglyMeasurable Y ν) (hf : ∀ x, |f x| ≤ h x * Y x) {p r : ℝ≥0∞} (hp : 2 ≤ p)
    (hp' : p ≤ 6) (he : p⁻¹ + 2⁻¹ = r⁻¹) : eLpNorm f r ν ≤
      ENNReal.ofReal sourceFactor * ((eLpNorm h 2 ν + eLpNorm d 2 ν) * eLpNorm Y 2 ν) := by
  have hk := H.continuous_left
  have h₀ : (0:ℝ) ≤ sourceFactor := zero_le_one.trans one_le_sourceFactor
  have h₁ : eLpNorm h p ν ≤ ENNReal.ofReal sourceFactor * (eLpNorm h 2 ν + eLpNorm d 2 ν) := by
    refine (norm_between hk.norm.measurable hp hp').trans (max_le ?_ ?_)
    · refine le_self_add.trans (le_mul_of_one_le_left' ?_)
      exact ENNReal.one_le_ofReal.mpr one_le_sourceFactor
    · exact (H.six z one_le_two hc (.inl mh.2)).trans (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_add_self)
  refine (Initial.RowHolder.extended he hk.aestronglyMeasurable mY
    (.of_forall fun x => ?_)).trans ((mul_le_mul_left h₁ _).trans_eq (mul_assoc _ _ _))
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (H.nonneg x)]
  exact (hf x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (H.nonneg x))

/-- A finite array of continuous functions is bounded by the sum of its entries. -/
theorem array_norm_le {ι : Type*} [Fintype ι] {V : ι → M → ℝ} (hV : ∀ i, Continuous (V i))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => arrayNorm fun i => V i x) p ν ≤ ∑ i, eLpNorm (V i) p ν := by
  have h₁ : eLpNorm (fun x => arrayNorm fun i => V i x) p ν ≤
      eLpNorm (∑ i, fun x => ‖V i x‖) p ν := eLpNorm_mono fun x => by
    rw [Finset.sum_apply,Real.norm_of_nonneg (arrayNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    exact norm_le_sum fun i => V i x
  refine h₁.trans ((eLpNorm_sum_le (fun i _ => (hV i).norm.aestronglyMeasurable) hp).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _

/-- The Sobolev inequality for the frame derivatives of `u`. The offset vanishes in `L²`. -/
theorem gradient_three (F : Frame g) (hc : Comparable (metric g z) 2) (hu : ContMDiff I ℝ₀ ∞ u)
    (h₂ : MemLp (hg.differentialNorm u) 2 ν) (hs : eLpNorm (second F u) (3/2) ν < ⊤) :
    eLpNorm (hg.differentialNorm u) 3 ν ≤
      ENNReal.ofReal (3 * leafCost 2) * eLpNorm (second F u) (3/2) ν := by
  haveI : T2Space M := GlobalChart.hausdorff z
  have hv (j : Fin 3) := along_smooth F hg hu j
  have h₁ (j : Fin 3) : eLpNorm (Green.covectorLength g (mvfderiv I (along F j u))) (3/2) ν ≤
      eLpNorm (second F u) (3/2) ν := eLpNorm_mono fun x => by
    rw [Real.norm_of_nonneg (Frame.length_nonneg _ _),Real.norm_of_nonneg (second_nonneg F u x)]
    exact F.second_length hg (fun j => mvfderiv I (along F j u)) j x
  have h₃ (j : Fin 3) : eLpNorm (along F j u) 3 ν ≤
      ENNReal.ofReal (leafCost 2) * eLpNorm (second F u) (3/2) ν := by
    have m₁ : MemLp (Green.covectorLength g (mvfderiv I (along F j u))) (ENNReal.ofReal (3/2)) ν :=
      ⟨(length_continuous hg (hv j)).aestronglyMeasurable,by
        rw [ofReal_three_halves]
        exact (h₁ j).trans_lt hs⟩
    obtain ⟨c,-,-,h₄,h₅⟩ := (sobolev_leaf z hg one_le_two hc).1 (3/2)
      (by simp [gradientExponents]) _ _ (classical_differential hg (hv j)) m₁
    have hc₀ : c = 0 := h₅ 2 one_le_two (by simp) ⟨(hv j).continuous.aestronglyMeasurable,
      (eLpNorm_mono fun x => by
        rw [Real.norm_of_nonneg (hg.differentialNorm_nonneg u x),← length_differential hg]
        exact along_le F hg u j x).trans_lt h₂.2⟩
    simp only [hc₀,sub_zero,gain_values.2.1,ofReal_three_halves,ENNReal.ofReal_ofNat] at h₄
    exact h₄.trans (mul_le_mul_right (h₁ j) _)
  have h₄ : hg.differentialNorm u = fun x => arrayNorm fun j => along F j u x :=
    funext fun x => (congrFun (length_differential hg u) x).symm.trans (length_along F hg u x)
  rw [h₄]
  refine (array_norm_le (fun j => (hv j).continuous) (by norm_num)).trans
    ((Finset.sum_le_sum fun j _ => h₃ j).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← ENNReal.ofReal_ofNat 3,← mul_assoc,← ENNReal.ofReal_mul zero_le_three]

end Entry

theorem potentialFactor_nonneg : 0 ≤ potentialFactor 2 := by
  have h := S₃_pos
  unfold potentialFactor GlobalChart.sobolevFactor
  positivity

/-- All bounds for one entry. The source is bounded by `h Y`, where `h` is a length with derivative
length `d`. -/
theorem entry_bounds {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (R : ℝ) (N : ℝ → ℝ) (γ β : ℝ), Tolerances N γ β →
    ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M] [MeasurableSpace M]
      [BorelSpace M] [SecondCountableTopology M] (g : BilinearField I M) (hg : IsRiemannian I g)
      (z : Diffeomorph I I M X ∞) (F : Frame g), HessianData z F hg R K γ β →
    ∀ u h d Y : M → ℝ, ContMDiff I ℝ₀ ∞ u → Length hg h d → (∀ x, 0 ≤ Y x) →
      MemLp u 6 (volumeMeasure hg) → MemLp (hg.differentialNorm u) 2 (volumeMeasure hg) →
      MemLp h 2 (volumeMeasure hg) → MemLp d 2 (volumeMeasure hg) →
      MemLp Y 2 (volumeMeasure hg) → (∀ x, |laplacian hg u x| ≤ h x * Y x) →
      eLpNorm u 4 (volumeMeasure hg) + eLpNorm u 6 (volumeMeasure hg) +
          (⨆ x, ENNReal.ofReal |u x|) + eLpNorm (hg.differentialNorm u) 2 (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm u) 3 (volumeMeasure hg) +
          eLpNorm (second F u) (3/2) (volumeMeasure hg) ≤
        ENNReal.ofReal C * ((eLpNorm h 2 (volumeMeasure hg) + eLpNorm d 2 (volumeMeasure hg)) *
          eLpNorm Y 2 (volumeMeasure hg)) := by
  obtain ⟨C₁,hC₁,energy⟩ := leaf_energy
  have hc₀ := one_le_sourceFactor
  have hc₁ : 0 ≤ sourceFactor := zero_le_one.trans hc₀
  have hH := hessianCost_ge_one (zero_le_one.trans hK)
  have hH₀ : 0 ≤ hessianCost K := zero_le_one.trans hH
  have hL₀ : 0 ≤ 3 * leafCost 2 :=
    mul_nonneg zero_le_three (zero_le_one.trans (leafCost_ge_one one_le_two))
  have hP := potentialFactor_nonneg
  set E := C₁ * sourceFactor
  have hE : 0 ≤ E := mul_nonneg hC₁.le hc₁
  set D := hessianCost K * (sourceFactor + E)
  have hD₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le hH (by linarith)
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hG : 0 ≤ 3 * leafCost 2 * D := mul_nonneg hL₀ hD
  refine ⟨E + E + potentialFactor 2 + E + 3 * leafCost 2 * D + D,by linarith,?_⟩
  intro R N γ β hT M _ _ _ _ _ _ g hg z F hd u h d Y hu H hY u₆ u₂ mh md mY hf
  have hc := hd.comparable
  set A := (eLpNorm h 2 (volumeMeasure hg) + eLpNorm d 2 (volumeMeasure hg)) *
    eLpNorm Y 2 (volumeMeasure hg) with hA
  have hA₀ : A < ⊤ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨mh.2,md.2⟩) mY.2
  have source {p r : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≤ 6) (he : p⁻¹ + 2⁻¹ = r⁻¹) :
      eLpNorm (laplacian hg u) r (volumeMeasure hg) ≤ ENNReal.ofReal sourceFactor * A :=
    source_norm z hc H mh mY.1 hf hp hp' he
  have mem {r : ℝ≥0∞} (h : eLpNorm (laplacian hg u) r (volumeMeasure hg) ≤
      ENNReal.ofReal sourceFactor * A) : MemLp (laplacian hg u) r (volumeMeasure hg) :=
    ⟨(laplacian_continuous hg hu).aestronglyMeasurable,
      h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA₀)⟩
  -- the pairs `(12/5,2)`, `(3,2)` and `(6,2)`
  have s₁ := source (p := 12/5) (r := 12/11)
    (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num)
    (ENNReal.div_le_of_le_mul (by norm_num)) (by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      norm_num)
  have s₂ := source (p := 3) (r := 6/5) (by norm_num) (by norm_num) (by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      norm_num)
  have s₃ := source (p := 6) (r := 3/2) (by norm_num) le_rfl (by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      norm_num)
  obtain ⟨⟨e₁,e₂⟩,e₃⟩ := energy M g hg z hc u hu u₆ u₂ (mem s₂)
  have b₆ := ofReal_scale hC₁.le e₁ s₂
  have b₂ := ofReal_scale hC₁.le e₂ s₂
  have b₄ := ofReal_scale hC₁.le (e₃ (mem s₁)) s₁
  -- the ordered Hessian and the third norm of the differential
  have hl := length_differential hg u
  have h₁ := (LeafHessian.hessian_estimates z F hg hT hd hu).1 (hl.symm ▸ u₂)
  rw [hl] at h₁
  have bs : eLpNorm (second F u) (3/2) (volumeMeasure hg) ≤ ENNReal.ofReal D * A :=
    ofReal_scale hH₀ (le_self_add.trans h₁) (ofReal_add_scale hc₁ hE s₃ b₂)
  have b₃ := ofReal_scale hL₀ (gradient_three z F hc hu u₂
    (bs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA₀))) bs
  -- the supremum
  have bp : (⨆ x, ENNReal.ofReal |u x|) ≤ ENNReal.ofReal (potentialFactor 2) * A := by
    refine iSup_le fun x => (ENNReal.ofReal_le_ofReal (potential_abs z one_le_two hc H mh md mY hY
      hu u₆ u₂ (.of_forall hf) x)).trans ?_
    rw [mul_assoc,ENNReal.ofReal_mul hP,ENNReal.ofReal_mul (ReferenceLapse.N_nonneg d),
      ReferenceLapse.N,ReferenceLapse.N,ENNReal.ofReal_toReal md.2.ne,ENNReal.ofReal_toReal mY.2.ne]
    exact mul_le_mul_right (mul_le_mul_left le_add_self _) _
  exact ofReal_add_scale (by positivity) hD (ofReal_add_scale (by positivity) hG (ofReal_add_scale
    (by positivity) hE (ofReal_add_scale (by positivity) hP (ofReal_add_scale hE hE b₄ b₆) bp)
      b₂) b₃) bs

end Curvature.ProductSlab.ProductSource
