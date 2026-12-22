import Curvature.Graph.JetBound.Composition

/-!
# Maximal jets on an open set

Lemma `st:fd094-2:jet-products`. The finite maximum includes the value.
The composition constant depends only on the derivative order. The
binomial sum keeps the factor 2^m even for local smooth representatives.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.JetProducts

open Graph.JetBound (finite)

variable {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m k : ℕ} {u : E → F} {v : E → G} {x : E} {L d : ℝ}

def jet (m : ℕ) (u : E → F) (x : E) : ℝ :=
  (range (m+1)).sup' (⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩) fun j => ‖iteratedFDeriv ℝ j u x‖

theorem term (hk : k ≤ m) : ‖iteratedFDeriv ℝ k u x‖ ≤ jet m u x :=
  le_sup' (fun j => ‖iteratedFDeriv ℝ j u x‖) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem jet_le (h : ∀ j ≤ m, ‖iteratedFDeriv ℝ j u x‖ ≤ L) : jet m u x ≤ L :=
  sup'_le _ _ fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem value : ‖u x‖ ≤ jet m u x := by
  simpa only [norm_iteratedFDeriv_zero] using term (u := u) (x := x) (Nat.zero_le m)

theorem nonneg : 0 ≤ jet m u x := (norm_nonneg (u x)).trans (value (m := m) (u := u) (x := x))

theorem mono (hk : k ≤ m) : jet k u x ≤ jet m u x :=
  jet_le fun _ hj => term (hj.trans hk)

def C (m : ℕ) : ℝ := max 1 ((range (m+1)).sup' (⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩)
  fun j => (Fintype.card (OrderedFinpartition j) : ℝ))

theorem one_le (m : ℕ) : 1 ≤ C m := le_max_left _ _

theorem partitions (hk : k ≤ m) : (Fintype.card (OrderedFinpartition k) : ℝ) ≤ C m :=
  (le_sup' (fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
    (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)

theorem composition {f : F → G} (hf : ContDiffAt ℝ ∞ f (u x))
    (hu : ContDiffAt ℝ ∞ u x) (hl : 1 ≤ L) (hb : jet m u x ≤ L)
    (hd : jet m f (u x) ≤ d) : jet m (f ∘ u) x ≤ C m * L^m * d := by
  have hd' := nonneg.trans hd
  refine jet_le fun k hk => ?_
  have h := Calculus.chain_scale_bound (hf.of_le (finite k)) (hu.of_le (finite k))
    hl (le_refl 1) hd' (fun j hj => (term (hj.trans hk)).trans hd)
    (fun j _ hj => ((term (hj.trans hk)).trans hb).trans_eq (mul_one _).symm)
  rw [one_pow,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (partitions hk) (pow_le_pow_right₀ hl hk)
      (pow_nonneg (zero_le_one.trans hl) _) (zero_le_one.trans (one_le _))) hd')

theorem bilinear (Q : F →L[ℝ] G →L[ℝ] H) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) (m : ℕ) :
    jet m (fun y => Q (u y) (v y)) x ≤ 2^m * ‖Q‖ * jet m u x * jet m v x := by
  have h₁ : 0 ≤ jet m u x := nonneg
  have h₂ : 0 ≤ jet m v x := nonneg
  refine jet_le fun k hk => ?_
  obtain ⟨U,hU,hu'⟩ := hu.contDiffOn (finite k) (by simp)
  obtain ⟨V,hV,hv'⟩ := hv.contDiffOn (finite k) (by simp)
  obtain ⟨O,ho,hop,hx⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  have h := Q.norm_iteratedFDerivWithin_le_of_bilinear
    (hu'.mono (ho.trans inter_subset_left)) (hv'.mono (ho.trans inter_subset_right))
      hop.uniqueDiffOn hx (le_refl (k : ℕ∞ω))
  simp only [iteratedFDerivWithin_of_isOpen _ hop hx] at h
  refine h.trans ?_
  calc
    _ ≤ ‖Q‖ * ∑ j ∈ range (k+1), (k.choose j : ℝ) * jet m u x * jet m v x := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (norm_nonneg Q)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
          (term ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk)) (by positivity))
        (term ((Nat.sub_le _ _).trans hk)) (norm_nonneg _) (by positivity)
    _ = 2^k * ‖Q‖ * jet m u x * jet m v x := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := by gcongr; norm_num

end Curvature.Optical.JetProducts
