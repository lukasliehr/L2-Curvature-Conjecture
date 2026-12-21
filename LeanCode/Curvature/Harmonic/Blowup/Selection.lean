import Curvature.Harmonic.RadiusProperties

/-!
# Point selection for a small harmonic radius

For `sc:harmonic:blowup-sequence`, maximize the distance to the unit
sphere divided by the positive truncated radius. Finiteness of the
truncation is independent of attainment of the harmonic radius.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Blowup

/-- The factor 1/2 leaves every point of the selected closed ball in
the original open unit ball, even if the radius-one level is attained. -/
theorem select {Y : Type*} [MetricSpace Y] {p : Y} {h : Y → ℝ}
    (hk : IsCompact {y | dist p y ≤ 1}) (hc : Continuous h)
    (hpos : ∀ y, dist p y ≤ 1 → 0 < h y) :
    ∃ (x : Y) (L : ℝ), dist p x < 1 ∧ 0 < h x ∧ h x ≤ h p ∧
      1 / (2 * h p) ≤ L ∧ 0 < L ∧ h x * L ≤ 1/2 ∧
      ∀ y, dist x y ≤ h x * L → dist p y < 1 ∧ h x / 2 ≤ h y := by
  let d : Y → ℝ := fun y => 1 - dist p y
  have hd : Continuous d := continuous_const.sub (continuous_const.dist continuous_id)
  have hp : dist p p ≤ 1 := by simp
  have hp' := hpos p hp
  have hdiv : ContinuousOn (d / h) {y | dist p y ≤ 1} :=
    hd.continuousOn.div hc.continuousOn (fun y hy => (hpos y hy).ne')
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn ⟨p,hp⟩ hdiv
  have hs := hpos x hx
  have hmax (y) (hy : dist p y ≤ 1) : d y * h x ≤ d x * h y :=
    (div_le_div_iff₀ (hpos y hy) hs).mp (hm hy)
  have hx' : h x ≤ d x * h p := by simpa [d] using hmax p hp
  have hd₀ := pos_of_mul_pos_left (hs.trans_le hx') hp'.le
  have hd₁ : d x ≤ 1 := sub_le_self _ dist_nonneg
  let L := d x / (2 * h x)
  have hL : 0 < L := div_pos hd₀ (by positivity)
  have hxL : h x * L = d x / 2 := by unfold L; field_simp
  refine ⟨x,L,sub_pos.mp hd₀,hs,hx'.trans (mul_le_of_le_one_left hp'.le hd₁),?_,hL,
    hxL.trans_le (by linarith),fun y hy => ?_⟩
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  · rw [hxL] at hy
    have hdy : d x / 2 ≤ d y := by
      have ht := dist_triangle p x y
      unfold d at hy ⊢
      linarith
    have hy' : dist p y < 1 := sub_pos.mp ((half_pos hd₀).trans_le hdy)
    refine ⟨hy',le_of_mul_le_mul_left ?_ hd₀⟩
    exact (show d x * (h x / 2) = d x / 2 * h x by ring).trans_le
      ((mul_le_mul_of_nonneg_right hdy hs.le).trans (hmax y hy'.le))

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace X M]
    [IsManifold I ∞ M] [ConnectedSpace M] {g : BilinearField I M}
    (hg : IsRiemannian I g) {p : M} {ε : ℝ}

/-- The chosen scale is the actual radius, and all neighbours are
controlled before rescaling, with the closed endpoint included. -/
theorem select_scale (hk : IsCompact (closedBall hg p 2)) (hp : radius hg ε p < 1)
    (hpos : ∀ y ∈ closedBall hg p 1, 0 < radius hg ε y) :
    ∃ (x : M) (s L : ℝ), x ∈ hg.spatialBall p 1 ∧ 0 < s ∧
      s ≤ (radius hg ε p).toReal ∧ radius hg ε x = ENNReal.ofReal s ∧
      1 / (2 * (radius hg ε p).toReal) ≤ L ∧ 0 < L ∧ s * L ≤ 1/2 ∧
      ∀ y, hg.edist x y ≤ ENNReal.ofReal (s * L) → y ∈ hg.spatialBall p 1 ∧
        ENNReal.ofReal (s/2) ≤ radius hg ε y := by
  letI : MetricSpace M := hg.metric
  let h := fun y => (min (radius hg ε y) 1).toReal
  have hfin (y : M) : min (radius hg ε y) 1 ≠ ⊤ :=
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have htr (y : M) : ENNReal.ofReal (h y) = min (radius hg ε y) 1 :=
    ENNReal.ofReal_toReal (hfin y)
  have h₀ : h p = (radius hg ε p).toReal := by simp only [h, min_eq_left hp.le]
  have hLip : LipschitzWith 1 h := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact (ENNReal.ofReal_le_iff_le_toReal (hg.finite_edist x y)).mp (radius_min_one_abs_le hg ε x y)
  have he : {y | dist p y ≤ 1} = closedBall hg p 1 := by
    ext y
    change (hg.edist p y).toReal ≤ 1 ↔ 0 ≤ (1 : ℝ) ∧ hg.edist p y ≤ ENNReal.ofReal 1
    rw [and_iff_right zero_le_one, ENNReal.le_ofReal_iff_toReal_le (hg.finite_edist _ _) zero_le_one]
  have hK : IsCompact {y | dist p y ≤ 1} := by
    rw [he]
    exact hk.of_isClosed_subset (closedBall_closed _ _ _) fun y hy =>
      ⟨by norm_num,hy.2.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩
  have hplus (y) (hy : dist p y ≤ 1) : 0 < h y :=
    ENNReal.toReal_pos (lt_min (hpos y (he.subset hy)) zero_lt_one).ne' (hfin y)
  obtain ⟨x,L,hx,hs,hsp,hL,hL₀,hsize,hnear⟩ := select hK hLip.continuous hplus
  rw [h₀] at hsp hL
  have hs₁ : h x < 1 := hsp.trans_lt (by
    apply ENNReal.toReal_lt_of_lt_ofReal
    rwa [ENNReal.ofReal_one])
  have heq : radius hg ε x = ENNReal.ofReal (h x) := by
    rw [htr]
    by_cases h' : radius hg ε x ≤ 1
    · exact (min_eq_left h').symm
    · have h₁ : h x = 1 := by
        unfold h
        rw [min_eq_right (not_le.mp h').le, ENNReal.toReal_one]
      exact (hs₁.ne h₁).elim
  refine ⟨x,h x,L,(ENNReal.lt_ofReal_iff_toReal_lt (hg.finite_edist p x)).mpr hx,
    hs,hsp,heq,hL,hL₀,hsize,fun y hy => ?_⟩
  obtain ⟨hy',hle⟩ := hnear y ((ENNReal.le_ofReal_iff_toReal_le
    (hg.finite_edist _ _) (mul_pos hs hL₀).le).mp hy)
  exact ⟨(ENNReal.lt_ofReal_iff_toReal_lt (hg.finite_edist p y)).mpr hy',
    (ENNReal.ofReal_le_ofReal hle).trans ((htr y).le.trans (min_le_left _ _))⟩

end Curvature.Harmonic.Blowup
