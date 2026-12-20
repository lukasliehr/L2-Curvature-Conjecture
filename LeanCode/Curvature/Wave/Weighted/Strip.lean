import Curvature.Wave.Cutoff
import Curvature.Wave.System.Regular

/-!
# Weighted fields on a time prefix

Proposition 18.8, `sc:wave:finite-propagation`, part04.tex lines 532–539.
Inside the system domain we apply the product rule to the given fields.
Outside it, the weighted products are locally zero relative to the strip,
even though the unweighted representatives need have no regularity there.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Curvature.Wave

variable {d : ℕ} {T R v t₁ : ℝ} {D : Set (Point d)} {x₀ : Eucl d}
  {p : Point d} {f : Point d → ℝ}

/-- The product rule expression for the weighted time derivative. -/
def weightedDt (T : ℝ) (w f : Point d → ℝ) (p : Point d) : ℝ :=
  dt T w p * f p + w p * dt T f p

/-- The product rule expression for the weighted spatial derivative. -/
def weightedDx (w f : Point d → ℝ) (j : Fin d) (p : Point d) : ℝ :=
  dx w j p * f p + w p * dx f j p

theorem prefix_radius_nonneg (hv : 0 ≤ v) (hr : 0 < R - v * t₁) {s : ℝ} (hs : s ∈ Icc 0 t₁) :
    0 ≤ R - v * s :=
  hr.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hv) _)

private theorem time_in_slab (ht : t₁ ≤ T) (hp : p ∈ slab t₁) : p.1 ∈ Icc 0 T :=
  ⟨hp.1, hp.2.trans ht⟩

private theorem outside (hD : closedCone T R v x₀ ⊆ D) (ht : t₁ ≤ T)
    (hp : p ∈ slab t₁) (ho : p ∉ D) : R - v * p.1 < ‖p.2 - x₀‖ :=
  lt_of_not_ge fun h => ho (hD ⟨time_in_slab ht hp, h⟩)

/-- Glue a continuous field on a relatively open domain to zero outside
the closed cone. Its values are already zero on the overlap. -/
private theorem continuousOn_strip (ho : RelOpen T D) (hD : closedCone T R v x₀ ⊆ D)
    (ht : t₁ ≤ T) (hf : ContinuousOn f D)
    (hz : ∀ p ∈ slab t₁, R - v * p.1 ≤ ‖p.2 - x₀‖ → f p = 0) :
    ContinuousOn f (slab t₁) := by
  intro p hp
  by_cases h : p ∈ D
  · apply (hf p h).mono_of_mem_nhdsWithin
    obtain ⟨O, hO, rfl⟩ := ho
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨O, hO.mem_nhds h.2, fun _ hx => ⟨time_in_slab ht hx.2, hx.1⟩⟩
  · have hlt := outside hD ht hp h
    have hn : ∀ᶠ q : Point d in 𝓝 p, R - v * q.1 < ‖q.2 - x₀‖ :=
      (show IsOpen {q : Point d | R - v * q.1 < ‖q.2 - x₀‖} from
        isOpen_lt (by fun_prop) (by fun_prop)).eventually_mem hlt
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (hz p hp hlt.le)
    filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with q hq hq'
    exact hz q hq hq'.le

variable (n : ℕ)

/-- Continuity of the weighted product on the entire strip. -/
theorem continuousOn_weighted (ho : RelOpen T D) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) (ht : t₁ ≤ T) (hr : 0 < R - v * t₁)
    (hf : ContinuousOn f D) :
    ContinuousOn (coneWeight n R v x₀ * f) (slab t₁) := by
  refine continuousOn_strip ho hD ht ((continuous_coneWeight n R v x₀).continuousOn.mul hf) ?_
  intro p hp h
  rw [Pi.mul_apply, coneWeight_eq_zero n R v x₀ (prefix_radius_nonneg hv hr hp) h, zero_mul]

theorem weightedDt_eq_zero (hT : 0 < T) (ht : p.1 ∈ Icc 0 T)
    (hr : 0 ≤ R - v * p.1) (hout : R - v * p.1 ≤ ‖p.2 - x₀‖) :
    weightedDt T (coneWeight n R v x₀) f p = 0 := by
  rw [weightedDt, dt_coneWeight_eq_zero n R v x₀ hT ht hr hout,
    coneWeight_eq_zero n R v x₀ hr hout, zero_mul, zero_mul, add_zero]

theorem weightedDx_eq_zero (j : Fin d) (hr : 0 ≤ R - v * p.1)
    (hout : R - v * p.1 ≤ ‖p.2 - x₀‖) :
    weightedDx (coneWeight n R v x₀) f j p = 0 := by
  rw [weightedDx, dx_coneWeight_eq_zero n R v x₀ j hr hout,
    coneWeight_eq_zero n R v x₀ hr hout, zero_mul, zero_mul, add_zero]

theorem continuousOn_weightedDt (ho : RelOpen T D) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) (ht : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁)
    (hf : Regular T D f) :
    ContinuousOn (weightedDt T (coneWeight n R v x₀) f) (slab t₁) := by
  have hT := ht.1.trans_le ht.2
  have hw := regular_coneWeight n R v x₀ hT ho.subset_slab
  refine continuousOn_strip ho hD ht.2
    ((hw.dt_cont.mul hf.cont).add (hw.cont.mul hf.dt_cont)) ?_
  exact fun p hp h => weightedDt_eq_zero n hT (time_in_slab ht.2 hp)
    (prefix_radius_nonneg hv hr hp) h

theorem continuousOn_weightedDx (ho : RelOpen T D) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) (ht : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁)
    (hf : Regular T D f) (j : Fin d) :
    ContinuousOn (weightedDx (coneWeight n R v x₀) f j) (slab t₁) := by
  have hw := regular_coneWeight n R v x₀ (ht.1.trans_le ht.2) ho.subset_slab
  refine continuousOn_strip ho hD ht.2
    (((hw.dx_cont j).mul hf.cont).add (hw.cont.mul (hf.dx_cont j))) ?_
  exact fun p hp h => weightedDx_eq_zero n j (prefix_radius_nonneg hv hr hp) h

theorem hasDerivWithinAt_weighted (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (ht : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁) (hf : Regular T D f) (hp : p ∈ slab t₁) :
    HasDerivWithinAt (fun s => coneWeight n R v x₀ (s, p.2) * f (s, p.2))
      (weightedDt T (coneWeight n R v x₀) f p) (Icc 0 t₁) p.1 := by
  have hT := ht.1.trans_le ht.2
  have htime := time_in_slab ht.2 hp
  have hrad := prefix_radius_nonneg hv hr hp
  by_cases h : p ∈ D
  · have hw := regular_coneWeight n R v x₀ hT (Subset.rfl : slab T ⊆ slab T)
    exact ((hw.time p htime).mul (hf.time p h)).mono (Icc_subset_Icc le_rfl ht.2)
  · have hlt := outside hD ht.2 hp h
    rw [weightedDt_eq_zero n hT htime hrad hlt.le]
    refine (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · have hn : ∀ᶠ s in 𝓝 p.1, R - v * s < ‖p.2 - x₀‖ :=
        (show IsOpen {s : ℝ | R - v * s < ‖p.2 - x₀‖} from
          isOpen_lt (by fun_prop) continuous_const).eventually_mem hlt
      filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with s hs h'
      rw [coneWeight_eq_zero n R v x₀ (p := (s, p.2)) (prefix_radius_nonneg hv hr hs) h'.le,
        zero_mul]
    · rw [coneWeight_eq_zero n R v x₀ (p := p) hrad hlt.le, zero_mul]

theorem hasDerivAt_weighted_space (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (ht : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁)
    (hf : Regular T D f) (j : Fin d) (hp : p ∈ slab t₁) :
    HasDerivAt (fun s : ℝ => (coneWeight n R v x₀ * f)
      (p.1, p.2 + s • EuclideanSpace.single j 1))
      (weightedDx (coneWeight n R v x₀) f j p) 0 := by
  have hrad := prefix_radius_nonneg hv hr hp
  by_cases h : p ∈ D
  · have hw := regular_coneWeight n R v x₀ (ht.1.trans_le ht.2) (Subset.rfl : slab T ⊆ slab T)
    have hd := (hw.space j p (time_in_slab ht.2 hp)).mul (hf.space j p h)
    simpa only [zero_smul, add_zero, weightedDx, Pi.mul_apply] using! hd
  · have hlt := outside hD ht.2 hp h
    rw [weightedDx_eq_zero n j hrad hlt.le]
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    have hn : ∀ᶠ s : ℝ in 𝓝 0,
        R - v * p.1 < ‖p.2 + s • EuclideanSpace.single j 1 - x₀‖ := by
      have hO : IsOpen {s : ℝ | R - v * p.1 < ‖p.2 + s • EuclideanSpace.single j 1 - x₀‖} :=
        isOpen_lt continuous_const (by fun_prop)
      exact hO.eventually_mem (by simpa using hlt)
    filter_upwards [hn] with s hs
    rw [Pi.mul_apply, coneWeight_eq_zero n R v x₀
      (p := (p.1, p.2 + s • EuclideanSpace.single j 1)) hrad hs.le, zero_mul]

end Curvature.Wave
