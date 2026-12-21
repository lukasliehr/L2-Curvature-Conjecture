import Curvature.Einstein.State.Limit.Cauchy

/-!
# One limit for all Sobolev orders

For `st:fd029-3:iteration-limit`, each continuous Fourier lift converges
uniformly on the compact interval. Their images in physical L² coincide,
so the continuous representative at order two gives one field for every
order. The prescribed trace and the numerical bounds pass to this field.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (Hs indices)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k l : ℕ∞} {u : ℕ → Field V}
    {U : Field V} {t C : ℝ} {m : ℕ}
    (hu : ∀ n, Curve I k (u n))

theorem curve_limit_on (hc : IsCompact I) (hi : I.Nonempty)
    (hcontract : ∀ n : ℕ, pathSize I 0 (u (n+2) - u (n+1)) ≤
      pathSize I 0 (u (n+1) - u n) / 3)
    (hb : ∀ m : ℕ, ∃ B : ℝ, ∀ n, pathSize I (m+1) (u n) ≤ B) :
    ∃ U, ∃ hU : Curve I 0 U, ∀ m,
      TendstoUniformlyOn (fun n => (hu n).atOrder m) (hU.atOrder m) atTop I := by
  letI := FiniteDimensional.complete ℝ V
  choose w hw using fun m => Wave.Convergence.limit
    (all_orders_cauchy hu hcontract hb hc hi m)
  have he (m : ℕ) {t : ℝ} (ht : t ∈ I) :
      Hs.realPhysical (Nat.cast_nonneg m) (w m t) = Hs.realPhysical (Nat.cast_nonneg 2) (w 2 t) := by
    have hm := (Hs.realPhysical (Nat.cast_nonneg m)).continuous.continuousAt.tendsto.comp
      ((hw m).tendsto_at ht)
    have h₂ := (Hs.realPhysical (Nat.cast_nonneg 2)).continuous.continuousAt.tendsto.comp
      ((hw 2).tendsto_at ht)
    refine tendsto_nhds_unique (hm.congr ?_) h₂
    exact fun n => Lp.ext (((hu n).represents m ht).trans ((hu n).represents 2 ht).symm)
  let U : Field V := fun t => Hs.realRepresentative (w 2 t)
  have hr (m : ℕ) {t : ℝ} (ht : t ∈ I) :
      (Hs.realPhysical (Nat.cast_nonneg m) (w m t) : Domain → V) =ᵐ[volume] U t := by
    rw [he m ht]
    exact (Hs.realRepresentative_ae (by norm_num) _ _).symm
  have hU : Curve I 0 U := by
    refine ⟨fun _ _ => Hs.realRepresentative_continuous (by norm_num) _,fun m =>
      ⟨w m,?_,fun _ ht => hr m ht⟩⟩
    exact contDiffOn_zero.mpr ((hw m).continuousOn
      (Eventually.of_forall (fun n => ((hu n).regular m).continuousOn)).frequently)
  exact ⟨U,hU,fun m => (hw m).congr_right (fun _ ht => hU.unique m ht _ (hr m ht))⟩

theorem curve_limit {T : ℝ} (hT : 0 < T)
    (hu : ∀ n, Curve (Icc (-T) T) k (u n))
    (hcontract : ∀ n : ℕ, pathSize (Icc (-T) T) 0 (u (n+2) - u (n+1)) ≤
      pathSize (Icc (-T) T) 0 (u (n+1) - u n) / 3)
    (hb : ∀ m : ℕ, ∃ B : ℝ, ∀ n, pathSize (Icc (-T) T) (m+1) (u n) ≤ B) :
    ∃ U, ∃ hU : Curve (Icc (-T) T) 0 U, ∀ m,
      TendstoUniformlyOn (fun n => (hu n).atOrder m) (hU.atOrder m) atTop (Icc (-T) T) :=
  curve_limit_on hu isCompact_Icc (nonempty_Icc.mpr (neg_le_self hT.le)) hcontract hb

/-- The order bounds of the iteration start at order two. A higher
order also controls the immediately preceding one. -/
theorem curve_limit_of_higher {T : ℝ} (hT : 0 < T)
    (hu : ∀ n, Curve (Icc (-T) T) k (u n))
    (hcontract : ∀ n : ℕ, pathSize (Icc (-T) T) 0 (u (n+2) - u (n+1)) ≤
      pathSize (Icc (-T) T) 0 (u (n+1) - u n) / 3)
    (hb : ∀ m : ℕ, 2 ≤ m → ∃ B : ℝ, ∀ n, pathSize (Icc (-T) T) m (u n) ≤ B) :
    ∃ U, ∃ hU : Curve (Icc (-T) T) 0 U, ∀ m,
      TendstoUniformlyOn (fun n => (hu n).atOrder m) (hU.atOrder m) atTop (Icc (-T) T) := by
  refine curve_limit hT hu hcontract fun m => ?_
  obtain ⟨B,hB⟩ := hb (m+2) (by omega)
  exact ⟨B,fun n => ((hu n).pathSize_mono isCompact_Icc
    (nonempty_Icc.mpr (neg_le_self hT.le)) (Nat.le_succ (m+1))).trans (hB n)⟩

variable (hU : Curve I l U)

theorem limit_value {A : Domain → V}
    (hlim : TendstoUniformlyOn (fun n => (hu n).atOrder 0) (hU.atOrder 0) atTop I)
    (ht : t ∈ I) (ha : ∀ᶠ n in atTop, u n t = A) : U t = A := by
  obtain ⟨n,hn⟩ := ha.exists
  have he : ∀ᶠ j in atTop, (hu j).atOrder 0 t = (hu n).atOrder 0 t := by
    filter_upwards [ha] with j hj
    apply (hu n).unique 0 ht
    rw [hn,← hj]
    exact (hu j).represents 0 ht
  have h₀ : hU.atOrder 0 t = (hu n).atOrder 0 t := tendsto_nhds_unique
    ((hlim.tendsto_at ht).congr' he) tendsto_const_nhds
  rw [← hn]
  apply (Continuous.ae_eq_iff_eq volume (hU.continuous t ht) ((hu n).continuous t ht)).mp
  have hh := hU.represents 0 ht
  rw [h₀] at hh
  exact hh.symm.trans ((hu n).represents 0 ht)

variable (hlim : TendstoUniformlyOn (fun n => (hu n).atOrder m) (hU.atOrder m) atTop I)

include hu hU hlim

theorem pathSize_sub_tendsto (hi : I.Nonempty) :
    Tendsto (fun n => pathSize I m (u n - U)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs,abs_of_nonneg (pathSize_nonneg hi _ _)]
  refine lt_of_le_of_lt (pathSize_le hi ?_) (half_lt_self hε)
  intro t ht
  have h := (hn t ht).le
  rw [dist_comm,dist_eq_norm] at h
  exact ((hu n).size_sub_comparison hU m ht).1.trans h

theorem limit_size (ht : t ∈ I) :
    Tendsto (fun n => size m (u n t)) atTop (𝓝 (size m (U t))) := by
  have hh (α : Sobolev.MultiIndex 3) := ((Graph.part (V := V) m α).continuous.continuousAt.tendsto.comp
    (hlim.tendsto_at ht)).norm.pow 2
  have hs := (tendsto_finsetSum (indices 3 m) fun α _ => hh α).sqrt
  simp only [Function.comp_apply,← (hu _).size_sq m ht,← hU.size_sq m ht,
    Real.sqrt_sq (size_nonneg _ _)] at hs
  exact hs

theorem limit_bound (hc : IsCompact I) (hi : I.Nonempty)
    (hb : ∀ n, pathSize I m (u n) ≤ C) : pathSize I m U ≤ C :=
  pathSize_le hi fun _ ht => le_of_tendsto (limit_size hu hU hlim ht)
    (.of_forall fun n => ((hu n).size_le_pathSize hc m ht).trans (hb n))

end Curvature.Einstein.Iteration
