import Curvature.Recovery.CapProducts.StepBudget
import Curvature.Recovery.CapWords.Curvature

/-!
# One order of the cap induction

Lemma `st:fd177-1:induction-step`. The curvature representation, the word sources and the `TA` row
give the six rows of the induction. Their chain bounds `Y_j` by `D_j + W_j`, the root in `W_j` is
absorbed, and the equation of `A₀` without a linear term keeps the additional factor `η`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

universe u v w

namespace Curvature.Recovery.CapProducts

open CapWords (curvature_representation leading leading_norm)
open Connection (Setting)
open Harmonic (X)

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH N N₀ a c : ℝ} {κ : Type*} [Fintype κ] {U : M → κ → ℝ} {n j : ℕ} {s : P.J}
  {T : Set (X → ℝ)} {R : ℝ≥0∞}

theorem scale_budget {x G : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) (ha : q * c ≤ a)
    (hx : x ≤ ENNReal.ofReal q * (ENNReal.ofReal c * G)) : x ≤ ENNReal.ofReal a * G := by
  refine hx.trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hq]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) G

/-- A row for an array represented by `𝒬_j` and a family with the common bound `R`. -/
theorem array_row (hc : 1 ≤ c) (hN : 0 ≤ N) (ha : N * c ≤ a)
    (hq : ∀ F ∈ capQuadratic P B s j, eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal c * productSize P B η j s)
    (hT : ∀ F ∈ T, AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ R)
    (hQ : Represented (capQuadratic P B s j ∪ T) N fun x => U (P.leaf s x)) :
    P.slab.leaves.slice 2 U s ≤ ENNReal.ofReal a * (R + productSize P B η j s) :=
  scale_budget hN ha (represented_slice hQ (union_bound hc hq hT))

/-- A row for an array whose Laplacian is represented by `𝒬_j` and a family with the common
bound `R`. -/
theorem elliptic_row (h : CapSetting P B η L CS CH) (hc : 1 ≤ c) (hN : 0 ≤ N) (ha : CH * N * c ≤ a)
    (hf : P.slab.geometricSize η j s < ⊤)
    (hq : ∀ F ∈ capQuadratic P B s j, eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal c * productSize P B η j s)
    (hU : SmoothArray I U) (hr : ∀ b, EntryRegular P s fun x => jet C n U (P.leaf s x) b)
    (hT : ∀ F ∈ T, AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ R) (hR : R < ⊤)
    (hQ : Represented (capQuadratic P B s j ∪ T) N (capLap P s (jet C n U))) :
    P.slab.leaves.slice 2 (jet C (n + 2) U) s ≤
      ENNReal.ofReal a * (R + productSize P B η j s) :=
  scale_budget (mul_nonneg (zero_le_one.trans h.one_le_H) hN) ha
    (elliptic_jet h hU hr hQ (union_bound hc hq hT) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hR,productSize_lt_top h hf⟩)))

/-- The bound of a family of entries. -/
theorem entries_row (hU : SmoothArray I U) (p : ℕ) : ∀ F ∈ capEntries P s p U,
    AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ P.slab.leaves.slice 2 (jet C p U) s :=
  fun _ hF => capEntries_bound hU hF

/-- The `TA` row. -/
theorem rate_row (hc : 1 ≤ c) (ha : 3 ^ j * 2 ^ j * (18 * 17) * c ≤ a)
    (hq : ∀ F ∈ capQuadratic P B s j, eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal c * productSize P B η j s) :
    P.slab.leaves.slice 2 (jet C j (spaceRate C)) s ≤ ENNReal.ofReal a *
      (P.slab.leaves.slice 2 (jet C (j + 1) (timeArray C)) s +
        P.slab.leaves.slice 2 (jet C j (curvatureField C)) s + productSize P B η j s) := by
  refine array_row hc (by positivity) ha hq ?_ (rate_word_cap P B s j)
  rintro F (hF | hF)
  · have h := entries_row (timeArray_smooth C) (j + 1) F hF
    exact ⟨h.1,h.2.trans le_self_add⟩
  · have h := entries_row (curvature_smooth C) j F hF
    exact ⟨h.1,h.2.trans le_add_self⟩

/-- The six rows bound `Y_j` by `D_j + W_j`, and the row of `A₀` contains only `W_j`. -/
theorem step_rows (h : CapSetting P B η L CS CH) (hc : 1 ≤ c) (hN : 0 ≤ N) (hN₀ : 0 ≤ N₀)
    (ha₀ : N₀ * c ≤ a) (ha₁ : CH * N * c ≤ a)
    (ha₂ : 3 ^ (n + 1) * 2 ^ (n + 1) * (18 * 17) * c ≤ a)
    (hf : P.slab.geometricSize η (n + 1) s < ⊤)
    (hq : ∀ F ∈ capQuadratic P B s (n + 1), eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal c * productSize P B η (n + 1) s)
    (hT : ∀ F ∈ T, AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ P.slab.geometricSize η (n + 1) s)
    (hR : Represented (capQuadratic P B s (n + 1) ∪ T) N₀
      fun x => jet C (n + 1) (curvatureField C) (P.leaf s x))
    (hA : Represented (capQuadratic P B s (n + 1) ∪ capEntries P s (n + 1) (curvatureField C)) N
      (capLap P s (jet C n (spaceArray C))))
    (hA₀ : Represented (capQuadratic P B s (n + 1)) N (capLap P s (jet C n (timeArray C))))
    (hB : Represented (capQuadratic P B s (n + 1) ∪ capEntries P s (n + 1 + 1) (spaceArray C)) N
      (capLap P s (jet C (n + 1) (upper B.B))))
    (hV : Represented (capQuadratic P B s (n + 1) ∪ capEntries P s (n + 1) (spaceRate C)) N
      (capLap P s (jet C n (rateArray C B)))) :
    topSize P B (n + 1) s ≤ (1 + ENNReal.ofReal a) ^ 6 *
        (P.slab.geometricSize η (n + 1) s + productSize P B η (n + 1) s) ∧
      P.slab.leaves.slice 2 (jet C (n + 1 + 1) (timeArray C)) s ≤
        ENNReal.ofReal a * productSize P B η (n + 1) s := by
  have h₁ := h.finite (n + 1) s
  have y₀ := array_row hc hN₀ ha₀ hq hT hR
  have y₂ := elliptic_row (T := ∅) (R := 0) h hc hN ha₁ hf hq (timeArray_smooth C)
    (time_regular s h n) (fun F hF => hF.elim) ENNReal.zero_lt_top (by rwa [union_empty])
  rw [zero_add] at y₂
  have y₁ := elliptic_row h hc hN ha₁ hf hq (spaceArray_smooth C) (space_regular s h n)
    (entries_row (curvature_smooth C) (n + 1)) h₁.1 hA
  have y₃ := elliptic_row h hc hN ha₁ hf hq (potential_smooth B) (potential_regular s h n)
    (entries_row (spaceArray_smooth C) (n + 1 + 1)) (h.finite (n + 1 + 1) s).2.1 hB
  rw [slice_jet_grad 2 (upper B.B) (n + 1 + 1) s] at y₃
  have y₄ := elliptic_row h hc hN ha₁ hf hq (rateArray_smooth C B) (rate_regular s h n)
    (entries_row (spaceRate_smooth C) (n + 1)) h₁.2.2 hV
  exact ⟨rows_chain y₀ y₂ y₁ (rate_row hc ha₂ hq) y₃ y₄,y₂⟩

/-- The absorption and the return to `n_j` and `A₀`. -/
theorem step_close {K k : ℝ} (h : CapSetting P B η L CS CH) (hK : 0 ≤ K) (ha : 0 ≤ a) (hk : 1 ≤ k)
    (hka : (1 + a) ^ 6 = k) (hf : P.slab.geometricSize η (n + 1) s < ⊤)
    (hn : P.slab.orderedSize B n s ≤ ENNReal.ofReal K * P.slab.geometricSize η n s)
    (hY : topSize P B (n + 1) s ≤ (1 + ENNReal.ofReal a) ^ 6 *
      (P.slab.geometricSize η (n + 1) s + productSize P B η (n + 1) s))
    (hA₀ : P.slab.leaves.slice 2 (jet C (n + 1 + 1) (timeArray C)) s ≤
      ENNReal.ofReal a * productSize P B η (n + 1) s) :
    P.slab.orderedSize B (n + 1) s ≤
        ENNReal.ofReal (K + (4 * k + k ^ 2)) * P.slab.geometricSize η (n + 1) s ∧
      P.slab.leaves.slice 2 (jet C (n + 1 + 1) (timeArray C)) s ≤
        ENNReal.ofReal (a * (1 + √(4 * k + k ^ 2)) * η) * P.slab.geometricSize η (n + 1) s := by
  have hkA : (1 + ENNReal.ofReal a) ^ 6 = ENNReal.ofReal k := by
    rw [← hka,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one ha,
      ← ENNReal.ofReal_pow (by linarith)]
  rw [hkA] at hY
  obtain ⟨h₁,h₂⟩ := absorb_extended hk h.positive.le h.small hf
    (geometricSize_mono η s (Nat.sub_le (n + 1) 1)) (topSize_lt_top h (n + 1) s) hY
  constructor
  · refine (orderedSize_succ s n).trans ((add_le_add (hn.trans
      (mul_le_mul_right (geometricSize_mono η s n.le_succ) _)) h₁).trans_eq ?_)
    rw [← add_mul,← ENNReal.ofReal_add hK (by positivity)]
  · refine (hA₀.trans (mul_le_mul_right h₂ _)).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul ha,mul_assoc a]

end Cap

/-- **Lemma** `st:fd177-1:induction-step`. For `j ≥ 1` and `K, C₀, L, C_S, C_H ≥ 1` with `K ≥ L`
there is a constant `c` depending only on these parameters. On every cap with `D_j < ∞` and
`D₀ ≤ C₀ η` the bounds `n_i ≤ K D_i` and `‖d^(i+1) A₀‖₂ ≤ K η D_i` for `i < j` imply
`n_j ≤ c D_j` and `‖d^(j+1) A₀‖₂ ≤ c η D_j`. -/
theorem induction_step (j : ℕ) (hj : 1 ≤ j) (K C₀ L CS CH : ℝ) (hK : 1 ≤ K) (h₀ : 1 ≤ C₀)
    (hS : 1 ≤ CS) (hH : 1 ≤ CH) (hL : L ≤ K) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η : ℝ},
      CapSetting P B η L CS CH → ∀ s : P.J, P.slab.geometricSize η j s < ⊤ →
      P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (C₀ * η) →
      (∀ i < j, P.slab.orderedSize B i s ≤ ENNReal.ofReal K * P.slab.geometricSize η i s ∧
        P.slab.leaves.slice 2 (jet C (i + 1) (timeArray C)) s ≤
          ENNReal.ofReal (K * η) * P.slab.geometricSize η i s) →
      P.slab.orderedSize B j s ≤ ENNReal.ofReal c * P.slab.geometricSize η j s ∧
        P.slab.leaves.slice 2 (jet C (j + 1) (timeArray C)) s ≤
          ENNReal.ofReal (c * η) * P.slab.geometricSize η j s := by
  obtain ⟨n,rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1,by omega⟩
  obtain ⟨c,hc,hprod⟩ := product_bounds (n + 1) hj K C₀ CS hK h₀ hS
  obtain ⟨N,hN,hword⟩ := word_sources.{u,v,w} (n + 1) hj
  obtain ⟨N₀,hN₀,hcurv⟩ := curvature_representation.{v,w,u} (n + 1) hj
  have hH₀ : 0 ≤ CH := zero_le_one.trans hH
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have p₀ : 0 ≤ N₀ * c := mul_nonneg hN₀ hc₀
  have p₁ : 0 ≤ CH * N * c := mul_nonneg (mul_nonneg hH₀ hN) hc₀
  have p₂ : 0 ≤ 3 ^ (n + 1) * 2 ^ (n + 1) * (18 * 17) * c := by positivity
  obtain ⟨a,ha⟩ : ∃ a, a = N₀ * c + CH * N * c + 3 ^ (n + 1) * 2 ^ (n + 1) * (18 * 17) * c :=
    ⟨_,rfl⟩
  have ha₀ : 0 ≤ a := by linarith
  obtain ⟨k,hk⟩ : ∃ k, (1 + a) ^ 6 = k := ⟨_,rfl⟩
  have hk₁ : 1 ≤ k := hk ▸ one_le_pow₀ (by linarith)
  have hq : 0 ≤ 4 * k + k ^ 2 := by positivity
  have hb : 0 ≤ a * (1 + √(4 * k + k ^ 2)) := by positivity
  refine ⟨K + (4 * k + k ^ 2) + a * (1 + √(4 * k + k ^ 2)),by linarith,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C S Λ P B η h s hf hz hlow
  have hw := hword h s
  rw [Nat.add_sub_cancel] at hw
  have hR := hcurv h s
  rw [union_comm] at hR
  obtain ⟨hY,hA₀⟩ := step_rows (a := a) h hc hN hN₀ (by linarith) (by linarith) (by linarith) hf
    ((hprod h hL).2 s hf hz (lower_estimates h.small hK₀ hlow))
    (fun F hF => ⟨(leading_norm η s (n + 1) F hF).1.continuous.aestronglyMeasurable,
      (leading_norm η s (n + 1) F hF).2⟩) hR hw.1.1 hw.1.2.1 hw.1.2.2.1 hw.1.2.2.2
  obtain ⟨h₁,h₂⟩ := step_close h hK₀ ha₀ hk₁ hk hf (hlow n n.lt_succ_self).1 hY hA₀
  refine ⟨h₁.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _),
    h₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) h.positive.le

end Curvature.Recovery.CapProducts
