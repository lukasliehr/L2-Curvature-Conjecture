import Curvature.Showcase.Statement

/-!
# Euclidean space in the definitions of the showcase

The identity is the only preferred chart of `E3`, and the components of the Euclidean metric in it
are constant. So the Christoffel symbols, the curvature and all covariant derivatives of the zero
tensor vanish. The distance and the volume are the usual ones, every ball of radius `r` has the
volume `4/3 π r³`, and the restriction of the identity to `{|y| > 1}` is an asymptotically flat end.
All proofs start from the definitions and use mathlib only.
-/

open Set Filter MeasureTheory Manifold Bundle
open scoped ContDiff ENNReal NNReal Real Topology

noncomputable section

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

/-! ## Metrics with constant components -/

namespace LocalMetric

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : LocalMetric ι V)

omit [Fintype ι] [DecidableEq ι] in
theorem d_const (i : ι) (c : ℝ) (x : V) : P.d i (fun _ => c) x = 0 := by
  rw [d, fderivWithin_const_apply, zero_apply]

/-- All covariant derivatives of the zero tensor vanish, for every metric. -/
theorem nablas_zero {r : ℕ} (j : ℕ) : P.nablas (0 : V → (Fin r → ι) → ℝ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x a
    have hd : P.d (a 0) (fun _ => (0 : ℝ)) x = 0 := P.d_const _ _ _
    simp only [nablas, ih, nabla, Pi.zero_apply, hd, mul_zero, Finset.sum_const_zero, sub_zero]

variable {P} {A : Matrix ι ι ℝ} (h : ∀ x, P.g x = A)

include h

theorem Γ_of_const (m i j : ι) : P.Γ m i j = 0 := by
  funext x
  simp only [Γ, h, d_const, add_zero, sub_zero, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

theorem R_of_const (m l i j : ι) : P.R m l i j = 0 := by
  funext x
  have hd (n : ι) : P.d n (0 : V → ℝ) x = 0 := P.d_const n 0 x
  simp only [R, Γ_of_const h, hd, Pi.zero_apply, mul_zero, sub_zero, add_zero,
    Finset.sum_const_zero]

theorem Ric_of_const : P.Ric = 0 := by
  funext x a
  simp only [Ric, R_of_const h, Pi.zero_apply, Finset.sum_const_zero]

theorem nablas_Ric_of_const (j : ℕ) : P.nablas P.Ric j = 0 := by
  rw [Ric_of_const h, nablas_zero]

theorem nablas_Riem_of_const (j : ℕ) : P.nablas P.Riem j = 0 := by
  have hR : P.Riem = 0 := by
    funext x a
    simp only [Riem, R_of_const h, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hR, nablas_zero]

end LocalMetric

theorem normSq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (h : Matrix ι ι ℝ) :
    normSq h (0 : (Fin r → ι) → ℝ) = 0 := by
  simp only [normSq, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-! ## The Euclidean metric -/

/-- The Euclidean metric on `E3`: the inner product on every tangent space. -/
def flatMetric : Metric E3 where
  inner := (riemannianMetricVectorSpace E3).inner
  symm := (riemannianMetricVectorSpace E3).symm
  pos := (riemannianMetricVectorSpace E3).pos
  isVonNBounded := (riemannianMetricVectorSpace E3).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace E3).contMDiff.of_le le_top

/-- The components are `δᵢⱼ` in every chart that is a restriction of the identity. -/
theorem comp_flat {φ : OpenPartialHomeomorph E3 E3} (hφ : ⇑φ.symm = id) (y : E3) :
    comp φ flatMetric.inner y = 1 := by
  ext i j
  rw [comp, hφ, mfderiv_id]
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ) : E3) = _
  rw [EuclideanSpace.inner_single_left, Matrix.one_apply]
  simp

/-- The Riemannian distance is the Euclidean distance. -/
theorem dist_flat (x y : E3) : dist flatMetric x y = edist x y :=
  (IsRiemannianManifold.out (I := 𝓘₃) x y).symm

theorem complete_flat : Complete flatMetric := by
  intro u hu
  simp only [dist_flat] at hu
  exact cauchySeq_tendsto_of_complete (EMetric.cauchySeq_iff.mpr hu)

/-- The volume is the Lebesgue measure. -/
theorem vol_flat : vol flatMetric = (volume : Measure E3) := by
  have hv (x : E3) (B : Set E3) : (volume : Measure E3) B =
      ∫⁻ y in chartAt E3 x '' B, .ofReal √(comp (chartAt E3 x) flatMetric.inner y).det := by
    have hc (y : E3) : comp (chartAt E3 x) flatMetric.inner y = 1 := comp_flat rfl y
    have hB : chartAt E3 x '' B = B := image_id B
    simp only [hc, hB, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one, setLIntegral_one]
  ext B hB
  exact (Classical.epsilon_spec (p := fun μ : Measure E3 => ∀ x, ∀ B ⊆ (chartAt E3 x).source,
    MeasurableSet B → μ B =
      ∫⁻ y in chartAt E3 x '' B, .ofReal √(comp (chartAt E3 x) flatMetric.inner y).det)
    ⟨volume, fun x B _ _ => hv x B⟩ 0 B (subset_univ B) hB).trans (hv 0 B).symm

/-- The volume radius of Euclidean space is the volume of the unit ball. The data of the showcase
carry the Borel sets of their topology. -/
theorem volumeRadius_flat :
    @volumeRadius E3 _ _ _ (borel E3) flatMetric = .ofReal (4 / 3 * π) := by
  rw [← BorelSpace.measurable_eq (α := E3)]
  have h (x : E3) (r : ℝ≥0) (hr : r ∈ Ioc (0 : ℝ≥0) 1) :
      vol flatMetric {y | dist flatMetric x y < r} / r ^ 3 = .ofReal (4 / 3 * π) := by
    have hb : {y | dist flatMetric x y < r} = Metric.ball x r := by
      ext y
      rw [mem_setOf_eq, dist_flat, edist_comm, edist_lt_coe, Metric.mem_ball, ← coe_nndist,
        NNReal.coe_lt_coe]
    have h₀ : (r : ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hr.1.ne')
    rw [vol_flat, hb, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_coe_nnreal, mul_comm,
      ENNReal.mul_div_cancel_right h₀ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    congr 1
    ring
  calc volumeRadius flatMetric = ⨅ (_ : E3) (r ∈ Ioc (0 : ℝ≥0) 1), ENNReal.ofReal (4 / 3 * π) :=
        iInf_congr fun x => biInf_congr (h x)
    _ = .ofReal (4 / 3 * π) := by
        rw [iInf_const]
        exact biInf_const ⟨1, one_pos, le_rfl⟩

/-! ## The end -/

/-- The end of Euclidean space: the identity on `{|y| > 1}`. -/
def flatEnd : OpenPartialHomeomorph E3 E3 :=
  .ofSet {y | 1 < ‖y‖} (isOpen_lt continuous_const continuous_norm)

theorem weightedSq_zero (m : ℕ) (w : ℤ) : weightedSq m w (fun _ => 0) = 0 := by
  simp [weightedSq]

/-- The points outside of the end form the closed unit ball. -/
theorem compl_flatEnd : flatEnd.sourceᶜ = Metric.closedBall 0 1 := by
  ext y
  rw [mem_compl_iff, mem_closedBall_zero_iff, ← not_lt]
  rfl

theorem isEnd_flat : IsEnd flatEnd flatMetric.inner 0 where
  smooth := StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ (ofSet_mem_contDiffGroupoid _)
  compact := compl_flatEnd ▸ isCompact_closedBall 0 1
  target := rfl
  metric i j := by
    simp only [comp_flat (φ := flatEnd) rfl, sub_self, weightedSq_zero, ENNReal.zero_lt_top]
  second i j := (weightedSq_zero 1 0).trans_lt ENNReal.zero_lt_top

/-- The constant family of flat slices is asymptotically flat over every compact set of times. -/
theorem flatFamily {J : Set ℝ} (hJ : IsCompact J) :
    FlatFamily J (fun _ => flatMetric.inner) fun _ => 0 := by
  refine ⟨fun _ => flatEnd, fun _ _ => isEnd_flat, ?_, continuous_snd.continuousOn,
    continuous_snd.continuousOn, fun t _ i j => ?_⟩
  · change IsCompact (J ×ˢ flatEnd.sourceᶜ)
    exact hJ.prod isEnd_flat.compact
  · simp only [sub_self, weightedSq_zero]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

end Curvature.Showcase
