import Curvature.Analysis.Elementary.Calculus
import Curvature.Recovery.CapProducts.OrderRows

/-!
# Absorption in the cap induction

The estimates of Lemma `st:fd177-1:induction-step` for a given budget of the curvature
representation. The six rows in the order `𝐑`, `A₀`, `A`, `TA`, `dB`, `TB` bound the size `Y_j` by
`D_j + W_j`. The quadratic Young inequality absorbs the root of `Y_j` in `W_j`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

universe u v w

namespace Curvature.Recovery.CapProducts

open Connection (Setting)
open Harmonic (X)

/-! ### The chain of the rows -/

theorem chain_step {A T x y : ℝ≥0∞} (h : x ≤ A * y) (hy : y ≤ T) : T + x ≤ (1 + A) * T := by
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (h.trans (mul_le_mul_right hy A))

/-- The six rows in the order `𝐑`, `A₀`, `A`, `TA`, `dB`, `TB`. -/
theorem rows_chain {A D W R Z Y₁ Y₂ Y₃ Y₄ : ℝ≥0∞} (h₀ : R ≤ A * (D + W)) (h₂ : Y₂ ≤ A * W)
    (h₁ : Y₁ ≤ A * (R + W)) (hZ : Z ≤ A * (Y₂ + R + W)) (h₃ : Y₃ ≤ A * (Y₁ + W))
    (h₄ : Y₄ ≤ A * (Z + W)) :
    R + Z + (Y₁ + Y₂ + Y₃ + Y₄) ≤ (1 + A) ^ 6 * (D + W) := by
  have s₁ : D + W + R ≤ (1 + A) * (D + W) := chain_step h₀ le_rfl
  have s₂ : D + W + R + Y₂ ≤ (1 + A) * (D + W + R) :=
    chain_step h₂ (le_add_self.trans le_self_add)
  have s₃ : D + W + R + Y₂ + Y₁ ≤ (1 + A) * (D + W + R + Y₂) := chain_step h₁ (by
    rw [show D + W + R + Y₂ = R + W + (D + Y₂) by ring]
    exact le_self_add)
  have s₄ : D + W + R + Y₂ + Y₁ + Z ≤ (1 + A) * (D + W + R + Y₂ + Y₁) := chain_step hZ (by
    rw [show D + W + R + Y₂ + Y₁ = Y₂ + R + W + (D + Y₁) by ring]
    exact le_self_add)
  have s₅ : D + W + R + Y₂ + Y₁ + Z + Y₃ ≤ (1 + A) * (D + W + R + Y₂ + Y₁ + Z) :=
    chain_step h₃ (by
      rw [show D + W + R + Y₂ + Y₁ + Z = Y₁ + W + (D + R + Y₂ + Z) by ring]
      exact le_self_add)
  have s₆ : D + W + R + Y₂ + Y₁ + Z + Y₃ + Y₄ ≤ (1 + A) * (D + W + R + Y₂ + Y₁ + Z + Y₃) :=
    chain_step h₄ (by
      rw [show D + W + R + Y₂ + Y₁ + Z + Y₃ = Z + W + (D + R + Y₂ + Y₁ + Y₃) by ring]
      exact le_self_add)
  have hm {x y : ℝ≥0∞} (h : x ≤ y) : (1 + A) * x ≤ (1 + A) * y := mul_le_mul_right h _
  calc _ ≤ D + W + R + Y₂ + Y₁ + Z + Y₃ + Y₄ := by
        rw [show D + W + R + Y₂ + Y₁ + Z + Y₃ + Y₄ =
          R + Z + (Y₁ + Y₂ + Y₃ + Y₄) + (D + W) by ring]
        exact le_self_add
    _ ≤ (1 + A) * ((1 + A) * ((1 + A) * ((1 + A) * ((1 + A) * ((1 + A) * (D + W)))))) :=
        s₆.trans (hm (s₅.trans (hm (s₄.trans (hm (s₃.trans (hm (s₂.trans (hm s₁)))))))))
    _ = _ := by ring

/-! ### Absorption -/

/-- The root is absorbed by the quadratic Young inequality with `δ = 1/2`. -/
theorem absorb_root {k d d' y η : ℝ} (hk : 1 ≤ k) (hd' : 0 ≤ d') (hd : d' ≤ d) (hη : 0 ≤ η)
    (hη' : η ≤ 1) (hy : 0 ≤ y) (h : y ≤ k * (d + η * (d + √(d' * y)))) :
    y ≤ (4 * k + k ^ 2) * d ∧
      η * (d + √(d' * y)) ≤ (1 + √(4 * k + k ^ 2)) * η * d := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hd₀ : 0 ≤ d := hd'.trans hd
  have hs : √(d' * y) = √d' * √y := Real.sqrt_mul hd' y
  have hyo := quadratic_young (√y) (η * √d') k (δ := 1/2) (by norm_num)
  have h₁ : √y ^ 2 = y := Real.sq_sqrt hy
  have h₂ : (η * √d') ^ 2 ≤ d := by
    rw [mul_pow,Real.sq_sqrt hd']
    exact (mul_le_of_le_one_left hd' (pow_le_one₀ hη hη')).trans hd
  have h₃ : k ^ 2 * (η * √d') ^ 2 ≤ k ^ 2 * d := mul_le_mul_of_nonneg_left h₂ (sq_nonneg k)
  have h₄ : k * (η * d) ≤ k * d :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd₀ hη') hk₀
  have h₅ : y ≤ (4 * k + k ^ 2) * d := by
    rw [hs] at h
    rw [h₁] at hyo
    have h₆ : k * (d + η * (d + √d' * √y)) = k * d + k * (η * d) + k * √y * (η * √d') := by ring
    rw [h₆] at h
    have h₇ : k ^ 2 * (η * √d') ^ 2 / (4 * (1/2)) = 1/2 * (k ^ 2 * (η * √d') ^ 2) := by ring
    rw [h₇] at hyo
    linarith
  refine ⟨h₅,?_⟩
  have hc : 0 ≤ 4 * k + k ^ 2 := by positivity
  have h₆ : √(d' * y) ≤ √(4 * k + k ^ 2) * d := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hc]
    calc d' * y ≤ d * ((4 * k + k ^ 2) * d) := mul_le_mul hd h₅ hy hd₀
      _ = _ := by ring
  calc η * (d + √(d' * y)) ≤ η * (d + √(4 * k + k ^ 2) * d) := by gcongr
    _ = _ := by ring

/-- The absorption for finite extended sizes. -/
theorem absorb_extended {k η : ℝ} {D D' Y : ℝ≥0∞} (hk : 1 ≤ k) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hD : D < ⊤) (hD' : D' ≤ D) (hY : Y < ⊤)
    (h : Y ≤ ENNReal.ofReal k * (D + ENNReal.ofReal η * (D + (D' * Y) ^ (1/2:ℝ)))) :
    Y ≤ ENNReal.ofReal (4 * k + k ^ 2) * D ∧ ENNReal.ofReal η * (D + (D' * Y) ^ (1/2:ℝ)) ≤
      ENNReal.ofReal ((1 + √(4 * k + k ^ 2)) * η) * D := by
  have hex {x : ℝ≥0∞} (hx : x < ⊤) : ∃ r : ℝ, 0 ≤ r ∧ x = ENNReal.ofReal r :=
    ⟨x.toReal,ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal hx.ne).symm⟩
  obtain ⟨d,hd,rfl⟩ := hex hD
  obtain ⟨d',hd',rfl⟩ := hex (hD'.trans_lt hD)
  obtain ⟨y,hy,rfl⟩ := hex hY
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hs := Real.sqrt_nonneg (d' * y)
  have hr : (ENNReal.ofReal d' * ENNReal.ofReal y) ^ (1/2:ℝ) = ENNReal.ofReal √(d' * y) := by
    rw [← ENNReal.ofReal_mul hd',ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hd' hy) (by norm_num),
      Real.sqrt_eq_rpow]
  have hg : 0 ≤ η * (d + √(d' * y)) := mul_nonneg hη (add_nonneg hd hs)
  rw [hr,← ENNReal.ofReal_add hd hs,← ENNReal.ofReal_mul hη] at h ⊢
  rw [← ENNReal.ofReal_add hd hg,← ENNReal.ofReal_mul hk₀] at h
  obtain ⟨h₁,h₂⟩ := absorb_root hk hd' ((ENNReal.ofReal_le_ofReal_iff hd).mp hD') hη hη' hy
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk₀ (add_nonneg hd hg))).mp h)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ENNReal.ofReal_le_ofReal h₁,ENNReal.ofReal_le_ofReal h₂⟩

/-! ### The sizes -/

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH K : ℝ} {j : ℕ} {s : P.J}

variable (B) in
/-- The summand of order `i` in `n_i`, with `d^(i+2) B` written as `d^(i+1) dB`. -/
theorem ordered_summand (s : P.J) (i : ℕ) : P.slab.leaves.slice 2 (jet C i (curvatureField C)) s +
    P.slab.leaves.slice 2 (jet C (i + 1) (spaceArray C)) s +
    P.slab.leaves.slice 2 (jet C i (spaceRate C)) s +
    P.slab.leaves.slice 2 (jet C (i + 1) (gradArray C B)) s +
    P.slab.leaves.slice 2 (jet C (i + 1) (rateArray C B)) s ≤ P.slab.orderedSize B i s := by
  rw [← slice_jet_grad 2 (upper B.B) (i + 1) s]
  exact Finset.single_le_sum (f := fun i => P.slab.leaves.slice 2 (jet C i (curvatureField C)) s +
    P.slab.leaves.slice 2 (jet C (i + 1) (upper C.spatialA)) s +
    P.slab.leaves.slice 2 (jet C i (time C (upper C.spatialA))) s +
    P.slab.leaves.slice 2 (jet C (i + 2) (upper B.B)) s +
    P.slab.leaves.slice 2 (jet C (i + 1) (time C (upper B.B))) s) (fun _ _ => zero_le)
    (Finset.mem_range.mpr i.lt_succ_self)

/-- `n_(j+1) ≤ n_j + Y_(j+1)` -/
theorem orderedSize_succ (s : P.J) (n : ℕ) :
    P.slab.orderedSize B (n + 1) s ≤ P.slab.orderedSize B n s + topSize P B (n + 1) s := by
  rw [FramedSlab.orderedSize,Finset.sum_range_succ]
  refine add_le_add le_rfl ?_
  rw [slice_jet_grad 2 (upper B.B) (n + 1 + 1) s,topSize]
  refine le_of_le_of_eq (le_self_add (b := P.slab.leaves.slice 2
    (jet C (n + 1 + 1) (timeArray C)) s)) ?_
  ring

/-- The lower estimates for `j` follow from the bounds of `n_i` and `d^(i+1) A₀` for `i < j`. -/
theorem lower_estimates (hη : η ≤ 1) (hK : 0 ≤ K)
    (h : ∀ i < j, P.slab.orderedSize B i s ≤ ENNReal.ofReal K * P.slab.geometricSize η i s ∧
      P.slab.leaves.slice 2 (jet C (i + 1) (timeArray C)) s ≤
        ENNReal.ofReal (K * η) * P.slab.geometricSize η i s) : LowerEstimates P B K η j s where
  space i hi := (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
    ((ordered_summand B s i).trans (h i hi).1)
  time i hi := (h i hi).2.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK hη)) _)
  gradient i hi := (le_add_self.trans le_self_add).trans
    ((ordered_summand B s i).trans (h i hi).1)
  rate i hi := le_add_self.trans ((ordered_summand B s i).trans (h i hi).1)
  curvature i hi := (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
    ((ordered_summand B s i).trans (h i hi).1)
  spaceRate i hi := (le_add_self.trans (le_self_add.trans le_self_add)).trans
    ((ordered_summand B s i).trans (h i hi).1)

/-- The members of `𝒬_j` and of a second family have a common bound. -/
theorem union_bound {T : Set (X → ℝ)} {R : ℝ≥0∞} {c : ℝ} (hc : 1 ≤ c)
    (hq : ∀ F ∈ capQuadratic P B s j, eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal c * productSize P B η j s)
    (hT : ∀ F ∈ T, AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ R) :
    ∀ F ∈ capQuadratic P B s j ∪ T, AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤
        ENNReal.ofReal c * (R + productSize P B η j s) := by
  have hc' : 1 ≤ ENNReal.ofReal c := ENNReal.one_le_ofReal.mpr hc
  rintro F (hF | hF)
  · exact ⟨quadratic_measurable hF,(hq F hF).trans (mul_le_mul_right le_add_self _)⟩
  · exact ⟨(hT F hF).1,((hT F hF).2.trans (le_self_add (b := productSize P B η j s))).trans
      (le_mul_of_one_le_left zero_le hc')⟩

end Cap

end Curvature.Recovery.CapProducts
