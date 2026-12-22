import Curvature.Exterior.Column
import Curvature.Exterior.Coefficients.Family
import Curvature.Exterior.GraphDomain

/-!
# Uniform choices on the dyadic tail

For `st:a16-exterior:coefficients`, choose the scale and the low
constants before the higher coefficient bounds. The existential
statement for a chart at a centre supplies the graph at that same
centre, with the same model estimates through every order.
-/

open Filter Metric Set
noncomputable section

namespace Curvature.Exterior.Coefficients

structure Tail (Λ K : ℝ) (low : ℕ → ℝ) where
  start : ℕ
  ηb : ℝ
  τ : ℝ
  H : ℝ
  M : (ℕ → ℝ) → ℕ → ℝ
  large : 8 ≤ radius start
  threshold : ηb ∈ Ioc (0:ℝ) 1
  time : 0 < τ
  positive : 0 < H
  cost : ∀ A i, 0 < M A i
  depends : Column.Depends M
  charts : ∀ {p : Parameters} {η : ℝ} {f : Fields}, p.Λ = Λ → p.K = K →
    (∀ i ≤ 3, p.A i = low i) → Prefix p η f → η ≤ ηb →
    Charts p η f start τ 2 H (M p.A)

theorem tail {Λ K : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (low : ℕ → ℝ) (ha : 0 ≤ low 3) :
    Nonempty (Tail Λ K low) := by
  obtain ⟨τ,M,ht,hM,he,h⟩ := Column.comparison_charts hΛ ha
  have h₃ : radius 3 = 8 := by norm_num [radius]
  obtain ⟨i,ε,hi,hε,hc⟩ := h K hK 3 h₃.ge low rfl
  have h₂ : (1:ℝ) ≤ 2 := by norm_num
  obtain ⟨j₀,hj₀,_,hwidth⟩ := choose_start h₂ i
  have hG := graphLimit_mem hK h₂ (hM low 0) (M low 1)
  let H := graphCost K 2 (M low 0) (M low 1)
  refine ⟨⟨j₀,min ε (graphLimit K 2 (M low 0) (M low 1)),τ,H,M,
    h₃.ge.trans (hi.trans (radius_mono hj₀)),⟨lt_min hε.1 hG.1,(min_le_left _ _).trans hε.2⟩,
    ht,graphCost_pos hK h₂ (hM low 0) _,hM,he,?_⟩⟩
  intro p η f h₁ h₂' hA d hη j hj c hcentre
  have hi' : p.jIn = 3 :=
    (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective (d.inner.trans h₃.symm)
  obtain ⟨e⟩ := hc p h₁ h₂' hi' hA η f d.input (hη.trans (min_le_left _ _))
    j (hj₀.trans hj) c hcentre
  have h₀ := he p.A low 0 (fun k hk => hA k (by omega))
  have h₁' := he p.A low 1 (fun k hk => hA k (by omega))
  have hsmall : η ≤ graphLimit p.K 2 (M p.A 0) (M p.A 1) := by
    rw [h₂',h₀,h₁']
    exact hη.trans (min_le_right _ _)
  obtain ⟨Y,hY⟩ := e.graph_domain (hwidth f d.input.time j hj) hsmall
  rw [h₂',h₀,h₁'] at hY
  exact ⟨e,Y,hY⟩

namespace Tail

variable {Λ K : ℝ} {low : ℕ → ℝ} (T : Tail Λ K low)

def cap (A : ℕ → ℝ) (m : ℕ) := 1 + ∑ i ∈ Finset.range (m+6), T.M A i

theorem one_le_cap (A : ℕ → ℝ) (m : ℕ) : 1 ≤ T.cap A m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (T.cost A i).le)

theorem le_cap (A : ℕ → ℝ) (m i : ℕ) (hi : i ≤ m+5) : T.M A i ≤ T.cap A m :=
  (Finset.single_le_sum (f := T.M A) (fun k _ => (T.cost A k).le)
    (Finset.mem_range.mpr (by omega : i < m+6))).trans (le_add_of_nonneg_left zero_le_one)

theorem cap_congr {A A' : ℕ → ℝ} {m : ℕ} (he : ∀ i ≤ m+7, A i = A' i) :
    T.cap A m = T.cap A' m := by
  unfold cap
  congr 1
  refine Finset.sum_congr rfl fun i hi => T.depends A A' i (fun k hk => he k ?_)
  have := Finset.mem_range.mp hi
  omega

end Tail
end Curvature.Exterior.Coefficients
