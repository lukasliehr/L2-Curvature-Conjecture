import Curvature.LeafInverse.Energy
import Curvature.LeafInverse.Euclidean.Constant
import Curvature.LeafInverse.Euclidean.Supremum
import Curvature.LeafInverse.Frame

/-!
# Sobolev inequalities and interpolation on a leaf

For `st:a25-leaf-inverse:sobolev`. In the global chart a function with differential in `L^p` is the
sum of a unique constant and a function in `L^(3p/(3-p))`. The Hölder bound gives the product form
of the supremum estimate. Its version with two derivatives applies the first part to `u` and to the
functions `e_j u`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafInverse
open Green (Covector WeakDifferential covectorLength pair)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open GlobalChart (metric)

local notation "I" => 𝓘(ℝ,X)

section Algebra

/-- Homogeneity of the geometric mean. -/
theorem mean_scale (K a b : ℝ≥0∞) :
    (K*a)^(1/2:ℝ) * (K*b)^(1/2:ℝ) = K * (a^(1/2:ℝ) * b^(1/2:ℝ)) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    mul_mul_mul_comm,← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

theorem mean_le (a b : ℝ≥0∞) : a^(1/2:ℝ) * (b+a)^(1/2:ℝ) ≤ b + a := by
  have h : (b+a)^(1/2:ℝ) * (b+a)^(1/2:ℝ) = b+a := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  exact (mul_le_mul_left (ENNReal.rpow_le_rpow le_add_self (by norm_num)) _).trans h.le

theorem rpow_le_square {Λ : ℝ} (hΛ : 1 ≤ Λ) : Λ^(3/2:ℝ) ≤ Λ^2 := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}
    (z : Diffeomorph I I M X ∞) {hg : IsRiemannian I g} {Λ : ℝ} {u : M → ℝ} {q : Covector M}

/-- Memberships on the leaf and in the chart agree. -/
theorem mem_chart_iff (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) {f : M → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) : MemLp f p (volumeMeasure hg) ↔ MemLp (f ∘ z.symm) p volume := by
  have h := scalar_norms z hg hΛ hc f hp
  exact and_congr (measurable_iff z hg hΛ hc)
    ⟨fun hf => h.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf),
      fun hf => h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩

/-- Normalization by a constant for every exponent between one and three. -/
theorem leaf_normalized (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) {p : ℝ} (hp : 1 < p)
    (hp' : p < 3) (hu : WeakDifferential hg univ u q)
    (hq : MemLp (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg)) :
    ∃ c : ℝ, MemLp (fun x => u x - c) (ENNReal.ofReal (gain p)) (volumeMeasure hg) ∧
      eLpNorm (fun x => u x - c) (ENNReal.ofReal (gain p)) (volumeMeasure hg) ≤
        ENNReal.ofReal (Λ^4 * gainCost p) *
          eLpNorm (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) := by
  have hr := (gain_range hp hp').1
  have h₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have h₂ : 1 ≤ ENNReal.ofReal (gain p) := ENNReal.one_le_ofReal.mpr (by linarith)
  obtain ⟨c,hm,hb⟩ := normalized hp hp' (coords_weak z hu)
    (coords_mem z hg hΛ hc h₁ (coords_measurable z hu.differential) hq)
  refine ⟨c,(mem_chart_iff z hΛ hc h₂).mpr hm,?_⟩
  have hs := (scalar_norms z hg hΛ hc (fun x => u x - c) h₂).2
  refine hs.trans ((mul_le_mul_right (hb.trans (mul_le_mul_right
    (coords_norms z hg hΛ hc q h₁).1 _)) _).trans ?_)
  have hl := zero_lt_one.trans_le hΛ
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (gainCost_nonneg p))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h₃ := rpow_le_square hΛ
  calc _ ≤ Λ^2 * gainCost p * Λ^2 := by
        have := gainCost_nonneg p
        gcongr
    _ = _ := by ring

theorem leaf_constant_unique (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) {s : ℝ≥0∞}
    (hs : 1 ≤ s) (ht : s ≠ ⊤) {c d : ℝ} (h₁ : MemLp (fun x => u x - c) s (volumeMeasure hg))
    (h₂ : MemLp (fun x => u x - d) s (volumeMeasure hg)) : c = d :=
  constant_unique (zero_lt_one.trans_le hs).ne' ht (U := u ∘ z.symm)
    ((mem_chart_iff z hΛ hc hs).mp h₁) ((mem_chart_iff z hΛ hc hs).mp h₂)

theorem leaf_constant_zero (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) {r s : ℝ≥0∞}
    (hr : 1 ≤ r) (hr' : r ≠ ⊤) (hs : 1 ≤ s) (ht : s ≠ ⊤) {c : ℝ}
    (h₁ : MemLp u r (volumeMeasure hg))
    (h₂ : MemLp (fun x => u x - c) s (volumeMeasure hg)) : c = 0 :=
  constant_zero (zero_lt_one.trans_le hr).ne' hr' (zero_lt_one.trans_le hs).ne' ht
    (U := u ∘ z.symm) ((mem_chart_iff z hΛ hc hr).mp h₁) ((mem_chart_iff z hΛ hc hs).mp h₂)

/-- The homogeneous Sobolev inequality for functions with some finite norm. -/
theorem leaf_sobolev (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) {p : ℝ} (hp : 1 < p)
    (hp' : p < 3) (hu : WeakDifferential hg univ u q)
    (hq : MemLp (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg)) {s : ℝ≥0∞}
    (hs : 1 ≤ s) (ht : s ≠ ⊤) (hm : MemLp u s (volumeMeasure hg)) :
    MemLp u (ENNReal.ofReal (gain p)) (volumeMeasure hg) ∧
      eLpNorm u (ENNReal.ofReal (gain p)) (volumeMeasure hg) ≤
        ENNReal.ofReal (Λ^4 * gainCost p) *
          eLpNorm (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) := by
  obtain ⟨c,h₁,h₂⟩ := leaf_normalized z hΛ hc hp hp' hu hq
  have hr := (gain_range hp hp').1
  have h₀ := leaf_constant_zero z hΛ hc hs ht (ENNReal.one_le_ofReal.mpr (by linarith))
    ENNReal.ofReal_ne_top hm h₁
  simp only [h₀,sub_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The endpoint from `L²` to `L⁶`. -/
theorem leaf_six (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ)
    (hu : WeakDifferential hg univ u q)
    (hq : MemLp (covectorLength g q) 2 (volumeMeasure hg)) {s : ℝ≥0∞} (hs : 1 ≤ s) (ht : s ≠ ⊤)
    (hm : MemLp u s (volumeMeasure hg)) :
    MemLp u 6 (volumeMeasure hg) ∧ eLpNorm u 6 (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ^4 * gainCost 2) * eLpNorm (covectorLength g q) 2 (volumeMeasure hg) := by
  have h₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h := leaf_sobolev z hΛ hc (p := 2) (by norm_num) (by norm_num) hu (h₂.symm ▸ hq) hs ht hm
  rwa [gain_values.1,h₂,show ENNReal.ofReal 6 = 6 from ENNReal.ofReal_ofNat 6] at h

/-- The product form of the supremum bound. -/
theorem leaf_supremum (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ)
    (hu : WeakDifferential hg univ u q) (h₆ : MemLp u 6 (volumeMeasure hg))
    (hq : MemLp (covectorLength g q) 6 (volumeMeasure hg)) :
    eLpNorm u ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal (Λ^4 * supCost) *
      (eLpNorm u 6 (volumeMeasure hg) ^ (1/2:ℝ) *
        (eLpNorm (covectorLength g q) 6 (volumeMeasure hg) +
          eLpNorm u 6 (volumeMeasure hg)) ^ (1/2:ℝ)) := by
  have hn : (1:ℝ≥0∞) ≤ 6 := by norm_num
  have hs := scalar_norms z hg hΛ hc u hn
  have hd := coords_norms z hg hΛ hc q hn
  have h := supremum (coords_weak z hu) ((mem_chart_iff z hΛ hc hn).mp h₆)
    (coords_mem z hg hΛ hc hn (coords_measurable z hu.differential) hq)
  have hl := zero_lt_one.trans_le hΛ
  have h₄ := ENNReal.ofReal_le_ofReal (rpow_le_square hΛ)
  have hs' := hs.1.trans (mul_le_mul_left h₄ _)
  have hb := (h.trans (mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow hs' (by norm_num))
    (ENNReal.rpow_le_rpow (add_le_add hd.1 hs') (by norm_num))) _))
  rw [← mul_add,mean_scale] at hb
  refine ((scalar_norms z hg hΛ hc u (p := ⊤) le_top).2.trans
    ((mul_le_mul_left h₄ _).trans (mul_le_mul_right hb _))).trans (le_of_eq ?_)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) supCost_nonneg)]
  congr 2
  ring

variable (F : Frame g) {r : Fin 3 → Covector M}

/-- The components of the differential gain three integrability exponents. -/
theorem component_six (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ)
    (hr : ∀ j, WeakDifferential hg univ (F.component q j) (r j))
    (hq : MemLp (covectorLength g q) 2 (volumeMeasure hg))
    (hd : MemLp (F.secondSize r) 2 (volumeMeasure hg)) (j : Fin 3) :
    MemLp (F.component q j) 6 (volumeMeasure hg) ∧
      eLpNorm (F.component q j) 6 (volumeMeasure hg) ≤
        ENNReal.ofReal (Λ^4 * gainCost 2) * eLpNorm (F.secondSize r) 2 (volumeMeasure hg) := by
  have hn (x : M) : ‖covectorLength g (r j) x‖ ≤ ‖F.secondSize r x‖ := by
    rw [Real.norm_of_nonneg (Frame.length_nonneg _ _),
      Real.norm_of_nonneg (F.secondSize_nonneg _ _)]
    exact F.second_length hg r j x
  have hrm : MemLp (covectorLength g (r j)) 2 (volumeMeasure hg) :=
    hd.mono (length_measurable z hg hΛ hc (coords_measurable z (hr j).differential))
      (.of_forall hn)
  have hvm : AEStronglyMeasurable (F.component q j) (volumeMeasure hg) :=
    (measurable_iff z hg hΛ hc).mpr
      (locallyIntegrableOn_univ.mp (coords_weak z (hr j)).1).aestronglyMeasurable
  have hv : MemLp (F.component q j) 2 (volumeMeasure hg) := hq.mono hvm (.of_forall fun x => by
    rw [Real.norm_of_nonneg (Frame.length_nonneg _ _),Real.norm_eq_abs]
    exact F.component_le hg q j x)
  have hw := leaf_six z hΛ hc (hr j) hrm (by norm_num) (by norm_num) hv
  exact ⟨hw.1,hw.2.trans (mul_le_mul_right (eLpNorm_mono hn) _)⟩

/-- `‖du‖₆ ≤ C ‖d²u‖₂`. -/
theorem differential_six (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ)
    (hu : WeakDifferential hg univ u q)
    (hr : ∀ j, WeakDifferential hg univ (F.component q j) (r j))
    (hq : MemLp (covectorLength g q) 2 (volumeMeasure hg))
    (hd : MemLp (F.secondSize r) 2 (volumeMeasure hg)) :
    MemLp (covectorLength g q) 6 (volumeMeasure hg) ∧
      eLpNorm (covectorLength g q) 6 (volumeMeasure hg) ≤
        ENNReal.ofReal (3 * (Λ^4 * gainCost 2)) *
          eLpNorm (F.secondSize r) 2 (volumeMeasure hg) := by
  have hw := component_six z F hΛ hc hr hq hd
  have h₀ : eLpNorm (covectorLength g q) 6 (volumeMeasure hg) ≤
      eLpNorm (∑ j, fun x => |F.component q j x|) 6 (volumeMeasure hg) := eLpNorm_mono fun x => by
    rw [Real.norm_of_nonneg (Frame.length_nonneg _ _),Finset.sum_apply]
    exact (F.length_le hg q x).trans (le_abs_self _)
  have h₁ : eLpNorm (covectorLength g q) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal (3 * (Λ^4 * gainCost 2)) *
        eLpNorm (F.secondSize r) 2 (volumeMeasure hg) := by
    refine h₀.trans ((eLpNorm_sum_le (fun j _ => (hw j).1.1.norm) (by norm_num)).trans
      ((Finset.sum_le_sum fun j _ => (eLpNorm_norm (F.component q j)).trans_le (hw j).2).trans
        (le_of_eq ?_)))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      ENNReal.ofReal_mul zero_le_three,ENNReal.ofReal_ofNat]
    rfl
  exact ⟨⟨length_measurable z hg hΛ hc (coords_measurable z hu.differential),
    h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.2)⟩,h₁⟩

/-- The supremum bound with two frame derivatives in `L²`. -/
theorem leaf_second (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ)
    (hu : WeakDifferential hg univ u q)
    (hr : ∀ j, WeakDifferential hg univ (F.component q j) (r j))
    (h₆ : MemLp u 6 (volumeMeasure hg)) (hq : MemLp (covectorLength g q) 2 (volumeMeasure hg))
    (hd : MemLp (F.secondSize r) 2 (volumeMeasure hg)) :
    eLpNorm u ⊤ (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ^4 * supCost * (3 * (Λ^4 * gainCost 2))) *
        (eLpNorm (covectorLength g q) 2 (volumeMeasure hg) ^ (1/2:ℝ) *
          (eLpNorm (F.secondSize r) 2 (volumeMeasure hg) +
            eLpNorm (covectorLength g q) 2 (volumeMeasure hg)) ^ (1/2:ℝ)) := by
  have hP : 0 ≤ Λ^4 * gainCost 2 := mul_nonneg (by positivity) (gainCost_nonneg 2)
  have h₂ := differential_six z F hΛ hc hu hr hq hd
  have h₃ := (leaf_six z hΛ hc hu hq (by norm_num) (by norm_num) h₆).2.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith :
      Λ^4 * gainCost 2 ≤ 3 * (Λ^4 * gainCost 2))) _)
  refine (leaf_supremum z hΛ hc hu h₆ h₂.1).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) supCost_nonneg),mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← mean_scale,mul_add]
  exact mul_le_mul' (ENNReal.rpow_le_rpow h₃ (by norm_num))
    (ENNReal.rpow_le_rpow (add_le_add h₂.2 h₃) (by norm_num))

end Curvature.LeafInverse
