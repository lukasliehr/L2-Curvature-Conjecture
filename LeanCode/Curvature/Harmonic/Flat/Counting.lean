import Curvature.Harmonic.Flat.Basic
import Curvature.Geometry.HarmonicBackground
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Counting translates of a separated set

For `sc:harmonic:flat-development` (part03.tex, lines 7991–8013), a
fixed-point-free affine isometry has a nonzero translation in a fixed
direction. Successive iterates of each lift are therefore separated by
one common distance. The disjoint balls around all the iterates would
have total volume growing faster than the ball containing them.
-/

open MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Flat

variable {A : X ≃ᵃⁱ[ℝ] X}

/-- Project the translation onto the orthogonal complement of the range
of the identity minus the linear part. A zero projection would yield a
fixed point. -/
theorem translation_direction (hn : ∀ x, A x ≠ x) :
    ∃ (e : X) (β : ℝ), ‖e‖ = 1 ∧ 0 < β ∧
      ∀ (x : X) (n : ℕ), ⟪e, A^[n] x⟫ = ⟪e, x⟫ + n * β := by
  let Q : X →ₗ[ℝ] X := A.linear.toLinearMap
  have ha (x : X) : A x = Q x + A 0 := by
    have h := A.map_vadd (0 : X) x
    change A (x + 0) = Q x + A 0 at h
    rwa [add_zero] at h
  let K := LinearMap.range (LinearMap.id - Q)
  have hb : A 0 ∉ K := by
    rintro ⟨x,hx⟩
    change x - Q x = A 0 at hx
    apply hn x
    rw [ha, ← hx]
    abel
  obtain ⟨y,hy,z,hz,hb'⟩ := (HarmonicBackground.finite_split K).2.2 (A 0)
  have hz0 : z ≠ 0 := by
    intro he
    apply hb
    rwa [← hb', he, add_zero]
  let e := NormedSpace.normalize z
  have he : e ∈ Kᗮ := Kᗮ.smul_mem ‖z‖⁻¹ hz
  have hβ : 0 < ⟪e, A 0⟫ := by
    rw [← hb', inner_add_right, Submodule.inner_left_of_mem_orthogonal hy he, zero_add]
    change 0 < ⟪‖z‖⁻¹ • z, z⟫
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  have step (x : X) : ⟪e, A x⟫ = ⟪e, x⟫ + ⟪e, A 0⟫ := by
    have h := Submodule.inner_left_of_mem_orthogonal (show x - Q x ∈ K from ⟨x,rfl⟩) he
    rw [inner_sub_right] at h
    rw [ha, inner_add_right, ← sub_eq_zero.mp h]
  refine ⟨e,_,NormedSpace.norm_normalize_eq_one_iff.mpr hz0,hβ,fun x n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,ih,Nat.cast_succ]
    ring

private theorem separated_iterates (hn : ∀ x, A x ≠ x) :
    ∃ β : ℝ, 0 < β ∧ ∀ (x : X) (i j : ℕ), i ≠ j → β ≤ dist (A^[i] x) (A^[j] x) := by
  obtain ⟨e,β,he,hβ,h⟩ := translation_direction hn
  refine ⟨β,hβ,fun x i j hij => ?_⟩
  have hgap : 1 ≤ |(i : ℝ) - j| := by
    rw [le_abs]
    rcases lt_or_gt_of_ne hij with h' | h'
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h'
      right
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h'
      left
      linarith
  have hle := abs_real_inner_le_norm e (A^[i] x - A^[j] x)
  rw [inner_sub_right, h, h, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
    abs_of_pos hβ, he, one_mul, ← dist_eq_norm] at hle
  exact (le_mul_of_one_le_left hβ.le hgap).trans hle

private theorem iterate_bound (A : X ≃ᵃⁱ[ℝ] X) (x : X) (i : ℕ) :
    ‖A^[i] x‖ ≤ ‖x‖ + i * ‖A 0‖ := by
  have ha (u : X) : ‖A u‖ ≤ ‖u‖ + ‖A 0‖ := by
    simpa only [A.dist_map, dist_zero_right] using dist_triangle (A u) (A 0) (0 : X)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact (ha _).trans (by linarith)

/-- Packing in Euclidean dimension three, with the unit ball volume
cancelled on the two sides. -/
theorem packing {ι : Type*} [Fintype ι] {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (x : ι → X) (hsep : Pairwise fun i j => σ + σ ≤ dist (x i) (x j))
    (hbound : ∀ i, σ + ‖x i‖ ≤ R) :
    (Fintype.card ι : ℝ) * σ ^ 3 ≤ R ^ 3 := by
  have hsub : (⋃ i, ball (x i) σ) ⊆ ball (0 : X) R :=
    iUnion_subset fun i => ball_subset_ball' (by rw [dist_zero_right]; exact hbound i)
  have hμ : volume.real (⋃ i, ball (x i) σ) ≤ volume.real (ball (0 : X) R) :=
    measureReal_mono hsub measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype (fun _ _ hij => ball_disjoint_ball (hsep hij))
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)] at hμ
  have hv (z : X) {r : ℝ} (hr : 0 < r) : volume.real (ball z r) = r^3 * (4*π/3) := by
    rw [measureReal_def,HarmonicBackground.ball_volume,max_eq_left hr.le,
      ENNReal.toReal_ofReal (by positivity)]
  simp only [hv _ hσ, hv _ hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hμ
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 4*π/3)).mp
  rwa [mul_assoc]

/-- The cubic growth at a fixed separation rules out a fixed-point-free
affine isometry acting within the fibres of the development. -/
theorem counting_translates {Y : Type*} [MetricSpace Y] {p : Y} {Φ : X → Y}
    (hg : Growth p) (hΦ : ∀ u v, dist (Φ u) (Φ v) ≤ dist u v)
    (hon : ∀ R > 0, SurjOn Φ (ball 0 R) (ball p R))
    (hA : ∀ u, Φ (A u) = Φ u) (hn : ∀ x, A x ≠ x) : False := by
  obtain ⟨δ,c,hδ,hc,hgrowth⟩ := hg
  obtain ⟨β,hβ,hsep⟩ := separated_iterates hn
  let σ := min β δ / 2
  let C := 2 + ‖A 0‖ + σ
  have hσ : 0 < σ := half_pos (lt_min hβ hδ)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨n,hlarge⟩ := exists_nat_gt (C ^ 3 / (c * σ ^ 3))
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hlarge
  have hn₀ : 0 < n := Nat.cast_pos.mp hn'
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  obtain ⟨s,hsub,hcard,hdist⟩ := hgrowth n hn₀
  have hl (y : s) : ∃ z ∈ ball (0 : X) ((n : ℝ)+1), Φ z = y.val :=
    hon _ (by positivity) (hsub y.property)
  choose L hL hΦL using hl
  have hiter (y : s) (i : ℕ) : Φ (A^[i] (L y)) = y.val := by
    induction i with
    | zero => exact hΦL y
    | succ i ih => rw [Function.iterate_succ_apply',hA,ih]
  let x (k : s × Fin (n+1)) := A^[k.2.val] (L k.1)
  have hd : Pairwise fun i j => σ + σ ≤ dist (x i) (x j) := by
    rintro ⟨y,i⟩ ⟨z,j⟩ hneq
    rw [show σ + σ = min β δ from add_halves _]
    by_cases hyz : y = z
    · subst z
      exact (min_le_left _ _).trans (hsep (L y) i.val j.val
        (fun h => hneq (Prod.ext rfl (Fin.ext h))))
    · have hd' := hdist y.property z.property (fun h => hyz (Subtype.ext h))
      refine (min_le_right _ _).trans (le_trans ?_ (hΦ _ _))
      simpa only [x,hiter] using hd'
  have hb (k) : σ + ‖x k‖ ≤ C * n := by
    rcases k with ⟨y,i⟩
    have hy := mem_ball_zero_iff.mp (hL y)
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hi' := mul_le_mul_of_nonneg_right hi (norm_nonneg (A 0))
    have hs' := mul_le_mul_of_nonneg_left hn₁ hσ.le
    dsimp only [x,C]
    linarith [iterate_bound A (L y) i.val]
  have hpack := packing hσ (mul_pos hC hn') x hd hb
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hpack
  push_cast at hpack
  apply hpack.not_gt
  calc
    (C * n)^3 = C^3 * (n : ℝ)^3 := mul_pow _ _ _
    _ < (n * (c * σ^3)) * (n : ℝ)^3 :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hlarge) (by positivity)
    _ = c * (n : ℝ)^3 * n * σ^3 := by ring
    _ ≤ (s.card : ℝ) * (n + 1) * σ^3 := by gcongr; linarith

end Curvature.Harmonic.Flat
