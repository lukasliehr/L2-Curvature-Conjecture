import Curvature.ProductSlab.Completed.InteriorLimit
import Curvature.ProductSlab.Completed.PathBounds
import Curvature.ProductSlab.Completed.VolumeForcing

/-!
# Cauchy sequences in `L²(dV)`

For step 1 of `st:fd160-1:path-limit`. A sequence of smooth functions on the strip which is Cauchy
in `L²(dV)` converges in `L²(dV)` and in `L²(dt dx)` on the cylinders, and a limit on the cylinders
is the limit in `L²(dV)`.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open TransportCap (square_norm)
open Wave.Normal (strip)

section General

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : ℕ → α → ℂ} {g : α → ℂ}

theorem cauchy_volume (hG : ∀ j, MemLp (G j) 2 μ)
    (hc : Tendsto (fun p : ℕ × ℕ => eLpNorm (fun x => G p.1 x - G p.2 x) 2 μ) atTop (𝓝 0)) :
    ∃ g, MemLp g 2 μ ∧ Tendsto (fun j => eLpNorm (fun x => G j x - g x) 2 μ) atTop (𝓝 0) := by
  have h (p : ℕ × ℕ) : ‖(hG p.1).toLp - (hG p.2).toLp‖ₑ =
      eLpNorm (fun x => G p.1 x - G p.2 x) 2 μ := by
    rw [← MemLp.toLp_sub,Lp.enorm_toLp]
    rfl
  obtain ⟨y,hy⟩ := limit_of_differences (u := fun j => (hG j).toLp) (hc.congr fun p => (h p).symm)
  refine ⟨y,Lp.memLp y,(tendsto_iff_enorm_sub_tendsto_zero.mp hy).congr fun j => ?_⟩
  rw [Lp.enorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((hG j).toLp) y,(hG j).coeFn_toLp] with x h₁ h₂
  rw [h₁,Pi.sub_apply,h₂]

theorem exhaust_bound {s : ℕ → Set α} (hm : Monotone s) (hs : ⋃ r, s r = univ) {u : α → ℂ}
    {C : ℝ≥0∞} (h : ∀ r, eLpNorm u 2 (μ.restrict (s r)) ≤ C) : eLpNorm u 2 μ ≤ C := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [square_norm,← setLIntegral_univ,← hs,setLIntegral_iUnion_of_directed _
    (hm.directed_le)]
  refine iSup_le fun r => ?_
  rw [← square_norm]
  exact pow_le_pow_left₀ zero_le (h r) 2

/-- A sequence which is Cauchy in the full norm and converges on the sets of an exhaustion
converges in the full norm. -/
theorem cauchy_identify {s : ℕ → Set α} (hm : Monotone s) (hs : ⋃ r, s r = univ)
    (hG : ∀ j, AEStronglyMeasurable (G j) μ) (hg : AEStronglyMeasurable g μ)
    (hc : Tendsto (fun p : ℕ × ℕ => eLpNorm (fun x => G p.1 x - G p.2 x) 2 μ) atTop (𝓝 0))
    (hl : ∀ r, Tendsto (fun j => eLpNorm (fun x => G j x - g x) 2 (μ.restrict (s r))) atTop
      (𝓝 0)) : Tendsto (fun j => eLpNorm (fun x => G j x - g x) 2 μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨⟨m,n⟩,hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hc ε hε)
  filter_upwards [eventually_ge_atTop m] with j hj
  refine exhaust_bound hm hs fun r => ?_
  have h₂ : Tendsto (fun k => ε + eLpNorm (fun x => G k x - g x) 2 (μ.restrict (s r))) atTop
      (𝓝 (ε + 0)) := tendsto_const_nhds.add (hl r)
  rw [add_zero] at h₂
  refine ge_of_tendsto h₂ ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  have hr {u : α → ℂ} (h : AEStronglyMeasurable u μ) : AEStronglyMeasurable u (μ.restrict (s r)) :=
    h.mono_measure Measure.restrict_le_self
  have he : (fun x => G j x - g x) = (fun x => G j x - G k x) + fun x => G k x - g x :=
    funext fun x => (sub_add_sub_cancel _ _ _).symm
  rw [he]
  refine (eLpNorm_add_le (hr ((hG j).sub (hG k))) (hr ((hG k).sub hg)) one_le_two).trans ?_
  exact add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hN (j,k) ⟨hj,hk⟩))
    le_rfl

end General

section Strip

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ} {f : ℝ × Space → ℂ}
  {G : ℕ → ℝ × Space → ℂ} {g : ℝ × Space → ℂ}

theorem strip_norm (W : Window S) (u : ℝ × Space → ℂ) :
    eLpNorm (fun q : W.J × Space => u (incl q)) 2 (W.dt.prod volume) =
      eLpNorm u 2 (volume.restrict (strip W.a W.b)) := by
  rw [strip_measure,Measure.restrict_univ,← (incl_preserving W).map_eq,
    (incl_measurable W).eLpNorm_map_measure]
  rfl

theorem incl_strip (q : W.J × Space) : incl q ∈ strip W.a W.b := ⟨q.1.2,mem_univ _⟩

theorem strip_continuous {E : Type*} [TopologicalSpace E] {u : ℝ × Space → E}
    (hu : ContinuousOn u (strip W.a W.b)) : Continuous fun q : W.J × Space => u (incl q) :=
  hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    incl_strip

variable (hc : D.Cut W lam K)
include hc

/-- Smooth functions on the strip with bounded spatial support are square integrable in `dV`. -/
theorem Framed.Cut.field_memLp (h : StripField W.a W.b f) :
    MemLp (fun q : W.J × Space => f (incl q)) 2 (D.vol W) := by
  refine hc.memLp_vol.mpr ?_
  obtain ⟨R,hR⟩ := h.support
  refine (strip_continuous h.smooth.continuousOn).memLp_of_hasCompactSupport ?_
  haveI : CompactSpace W.J := isCompact_iff_compactSpace.mp isCompact_Icc
  refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0 : Space) R))
    fun q hq => hR q.1 q.1.2 q.2 ?_
  by_contra hn
  exact hq ⟨mem_univ _,mem_closedBall_zero_iff.mpr (not_lt.mp hn)⟩

/-- Convergence in `L²(dV)` gives convergence on the cylinders. -/
theorem Framed.Cut.cylinder_of_total (hG : ∀ j, ContinuousOn (G j) (strip W.a W.b))
    (hg : AEStronglyMeasurable g (volume.restrict (strip W.a W.b)))
    (h : Tendsto (fun j => D.total W 2 fun q : W.J × Space => G j (incl q) - g (incl q)) atTop
      (𝓝 0)) : CylinderLimit W.a W.b G g := by
  refine ⟨fun j => (hG j).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ),hg,
    fun r => ?_⟩
  have h₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (√2 * lam ^ (3/4:ℝ))) h
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (cylinder_strip r))).trans ?_
  rw [← strip_norm W fun p => G j p - g p]
  exact (hc.total_bounds _).2

omit hc in
variable (D) in
theorem Framed.total_measurable
    (hg : AEStronglyMeasurable g (volume.restrict (strip W.a W.b))) :
    AEStronglyMeasurable (fun q : W.J × Space => g (incl q)) (D.vol W) := by
  rw [strip_measure,Measure.restrict_univ] at hg
  exact (hg.comp_measurePreserving (incl_preserving W)).mono_ac (D.vol_absolutelyContinuous W)

/-- A sequence of functions which is Cauchy in `L²(dV)` and converges on the cylinders converges to
the same limit in `L²(dV)`. -/
theorem Framed.Cut.total_of_cylinder
    (hG : ∀ j, MemLp (fun q : W.J × Space => G j (incl q)) 2 (D.vol W))
    (hl : CylinderLimit W.a W.b G g) (h : Tendsto (fun p : ℕ × ℕ =>
      D.total W 2 fun q : W.J × Space => G p.1 (incl q) - G p.2 (incl q)) atTop (𝓝 0)) :
    MemLp (fun q : W.J × Space => g (incl q)) 2 (D.vol W) ∧
      Tendsto (fun j => D.total W 2 fun q : W.J × Space => G j (incl q) - g (incl q)) atTop
        (𝓝 0) := by
  let s (r : ℕ) : Set (W.J × Space) := univ ×ˢ ball 0 r
  have hm : Monotone s := fun r r' hr =>
    prod_mono Subset.rfl (ball_subset_ball (Nat.cast_le.mpr hr))
  have hs : ⋃ r, s r = univ := by
    refine eq_univ_of_forall fun q => mem_iUnion.mpr ?_
    obtain ⟨n,hn⟩ := exists_nat_gt ‖q.2‖
    exact ⟨n,mem_univ _,mem_ball_zero_iff.mpr hn⟩
  have hgm := D.total_measurable hl.target
  have h₁ : Tendsto (fun j => D.total W 2 fun q : W.J × Space => G j (incl q) - g (incl q)) atTop
      (𝓝 0) := by
    refine cauchy_identify hm hs (fun j => (hG j).1) hgm h fun r => ?_
    have h₂ := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (lam ^ (3/2:ℝ))) ^
      (1 / (2:ℝ≥0∞)).toReal) (hl.limit r) (.inr (ENNReal.rpow_ne_top_of_nonneg
        ENNReal.toReal_nonneg ENNReal.ofReal_ne_top))
    rw [mul_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
      fun j => ?_
    have h₃ : (D.vol W).restrict (s r) ≤ ENNReal.ofReal (lam ^ (3/2:ℝ)) •
        (W.dt.prod volume).restrict (s r) :=
      (Measure.restrict_mono_measure hc.vol_le _).trans (Measure.restrict_smul _ _ _).le
    refine (eLpNorm_mono_measure _ h₃).trans (le_of_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul]
    refine congrArg _ ?_
    have h₄ : s r = incl ⁻¹' (Icc W.a W.b ×ˢ ball (0 : Space) r) :=
      Set.ext fun q => ⟨fun hq => ⟨q.1.2,hq.2⟩,fun hq => ⟨mem_univ _,hq.2⟩⟩
    have h₅ : (volume : Measure (ℝ × Space)).restrict (Icc W.a W.b ×ˢ ball (0 : Space) r) =
        ((stripTime W.a W.b).prod volume).restrict (Icc W.a W.b ×ˢ ball (0 : Space) r) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure Space)),← strip_measure,
        Measure.restrict_restrict (cylinder_measurable W.a W.b r),
        inter_eq_self_of_subset_left (cylinder_strip r)]
    rw [h₅,h₄,← ((incl_preserving W).restrict_preimage_emb (incl_measurable W) _).map_eq,
      (incl_measurable W).eLpNorm_map_measure]
    rfl
  refine ⟨?_,h₁⟩
  obtain ⟨j,hj⟩ := (h₁.eventually_lt_const ENNReal.zero_lt_top).exists
  refine ((hG j).sub ⟨(hG j).1.sub hgm,hj⟩).ae_eq (.of_forall fun q => ?_)
  exact sub_sub_cancel _ _

/-- A sequence of functions which is Cauchy in `L²(dV)` has a limit, also on the cylinders. -/
theorem Framed.Cut.total_limit (hG : ∀ j, StripField W.a W.b (G j))
    (h : Tendsto (fun p : ℕ × ℕ =>
      D.total W 2 fun q : W.J × Space => G p.1 (incl q) - G p.2 (incl q)) atTop (𝓝 0)) :
    ∃ g, Measurable g ∧ MemLp (fun q : W.J × Space => g (incl q)) 2 (D.vol W) ∧
      Tendsto (fun j => D.total W 2 fun q : W.J × Space => G j (incl q) - g (incl q)) atTop
        (𝓝 0) ∧ CylinderLimit W.a W.b G g := by
  obtain ⟨u,hu,hl⟩ := cauchy_volume (fun j => hc.field_memLp (hG j)) h
  obtain ⟨F,⟨g,hg,he⟩,-⟩ := hc.square_exists hu
  have h₁ : Tendsto (fun j => D.total W 2 fun q : W.J × Space => G j (incl q) - g (incl q)) atTop
      (𝓝 0) := by
    refine hl.congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [he] with q hq
    rw [← hq]
    rfl
  exact ⟨g,hg.measurable,hu.ae_eq he.symm,h₁,hc.cylinder_of_total
    (fun j => (hG j).smooth.continuousOn) hg.measurable.aestronglyMeasurable h₁⟩

end Strip
end Curvature.ProductSlab
