import Curvature.Coulomb.Window.DensityPaths

/-!
# Running norms in fixed volume

Lemma `st:fd180-3:running-norm`. For a continuous path in `L^p(dx)` on `[0,S]` and a density with
values in `[c,C]`, `0 < c`, the norms `v(t)` in `L^p(ρ dx)` are finite, bounded and continuous. The
function with the value `v(0)` at zero and the essential supremum of `v` over `(0,s)` at `s > 0` is
the maximum of `v` on `[0,s]`, and it is continuous on `[0,S]`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Coulomb.Window (LpPath densityMeasure density_norm density_norm_top)

section Running

variable {v : ℝ → ℝ≥0∞} {s S : ℝ}

/-- The running norm of `v`: the value `v(0)` at zero and the essential supremum over `(0,s)` at
other times `s`. -/
def runningNorm (v : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  if s = 0 then v 0 else eLpNorm v ⊤ (volume.restrict (Ioo 0 s))

theorem runningNorm_zero (v : ℝ → ℝ≥0∞) : runningNorm v 0 = v 0 := if_pos rfl

theorem runningNorm_pos (v : ℝ → ℝ≥0∞) (hs : 0 < s) :
    runningNorm v s = eLpNorm v ⊤ (volume.restrict (Ioo 0 s)) := if_neg hs.ne'

/-- The essential supremum over the open interval is the supremum over the closed one. -/
theorem open_norm (hs : 0 < s) (hv : ContinuousOn v (Icc 0 s)) :
    eLpNorm v ⊤ (volume.restrict (Ioo 0 s)) = ⨆ t ∈ Icc 0 s, v t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,eLpNorm_exponent_top,eLpNormEssSup]
  simp only [enorm_eq_self]
  let M := essSup v (volume.restrict (Icc 0 s))
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun t ht => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using le_iSup₂_of_le t ht le_rfl
  · have he : v =ᵐ[volume.restrict (Icc 0 s)] fun t => min (v t) M :=
      (ENNReal.ae_le_essSup v).mono fun _ h => (min_eq_left h).symm
    exact min_eq_left_iff.mp
      ((Measure.eqOn_Icc_of_ae_eq volume hs.ne he hv (hv.inf continuousOn_const)) ht).symm

theorem runningNorm_eq (hs : 0 ≤ s) (hv : ContinuousOn v (Icc 0 s)) :
    runningNorm v s = ⨆ t ∈ Icc 0 s, v t := by
  rcases hs.eq_or_lt with rfl | h
  · rw [runningNorm_zero]
    refine le_antisymm (le_iSup₂_of_le 0 ⟨le_rfl,le_rfl⟩ le_rfl) (iSup₂_le fun t ht => ?_)
    rw [le_antisymm ht.2 ht.1]
  · rw [runningNorm_pos v h,open_norm h hv]

/-- The running norm is a maximum. -/
theorem runningNorm_max (hs : 0 ≤ s) (hv : ContinuousOn v (Icc 0 s)) :
    ∃ t ∈ Icc 0 s, IsMaxOn v (Icc 0 s) t ∧ runningNorm v s = v t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) hv
  refine ⟨t,ht,hm,?_⟩
  rw [runningNorm_eq hs hv]
  exact le_antisymm (iSup₂_le fun r hr => hm hr) (le_iSup₂_of_le t ht le_rfl)

/-- The running supremum of a continuous function is continuous, up to both ends. -/
theorem runningSup_continuous (hv : ContinuousOn v (Icc 0 S)) :
    ContinuousOn (fun s => ⨆ t ∈ Icc 0 s, v t) (Icc 0 S) := by
  let F (t r : Icc (0:ℝ) S) := v (min t.val r.val)
  have hF : Continuous (Function.uncurry F) :=
    hv.comp_continuous (f := fun z : Icc (0:ℝ) S × Icc (0:ℝ) S => min z.1.val z.2.val)
      (by fun_prop) fun z => ⟨le_min z.1.property.1 z.2.property.1,
        (min_le_left _ _).trans z.1.property.2⟩
  have he (t : Icc (0:ℝ) S) : ⨆ r ∈ Icc 0 t.val, v r = sSup (F t '' univ) := by
    rw [sSup_image]
    refine le_antisymm (iSup₂_le fun r hr => ?_) (iSup₂_le fun r _ => ?_)
    · exact le_iSup₂_of_le ⟨r,hr.1,hr.2.trans t.property.2⟩ (mem_univ _)
        (le_of_eq (congrArg v (min_eq_right hr.2).symm))
    · exact le_iSup₂_of_le (min t.val r.val)
        ⟨le_min t.property.1 r.property.1,min_le_left _ _⟩ le_rfl
  rw [continuousOn_iff_continuous_restrict]
  exact (isCompact_univ.continuous_sSup (f := F) hF).congr fun t => (he t).symm

theorem runningNorm_continuous (hv : ContinuousOn v (Icc 0 S)) :
    ContinuousOn (runningNorm v) (Icc 0 S) :=
  (runningSup_continuous hv).congr fun _ hs =>
    runningNorm_eq hs.1 (hv.mono (Icc_subset_Icc_right hs.2))

end Running

section Paths

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    {I : Set ℝ} {V : ℝ → α → E}

/-- The norms of a path which is continuous in the norm are continuous. -/
theorem norm_continuous (hp : 1 ≤ p) (hm : ∀ t ∈ I, AEStronglyMeasurable (V t) μ)
    (hf : ∀ t ∈ I, eLpNorm (V t) p μ < ⊤)
    (hc : ∀ t ∈ I, Tendsto (fun s => eLpNorm (V s - V t) p μ) (𝓝[I] t) (𝓝 0)) :
    ContinuousOn (fun t => eLpNorm (V t) p μ) I := by
  intro t ht
  have hu := (tendsto_const_nhds (x := eLpNorm (V t) p μ)).add (hc t ht)
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm (V t) p μ)) (hc t ht)
    (.inl (hf t ht).ne)
  rw [add_zero] at hu
  rw [tsub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine tsub_le_iff_right.mpr ?_
    have h := eLpNorm_sub_le (hm s hs) ((hm s hs).sub (hm t ht)) hp
    rwa [sub_sub_cancel] at h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h := eLpNorm_add_le (hm t ht) ((hm s hs).sub (hm t ht)) hp
    rwa [add_sub_cancel] at h

theorem path_continuous [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hp : 1 ≤ p) (h : LpPath I p μ V) : ContinuousOn (fun t => eLpNorm (V t) p μ) I :=
  norm_continuous hp (fun t ht => (h.borel t ht).aestronglyMeasurable) h.finite h.continuous

end Paths

section Density

variable {E : Type*} [NormedAddCommGroup E] {ρ : Sobolev.Domain 3 → ℝ} {c C : ℝ}

/-- One finite constant bounds the norms in `ρ dx` by the norms in `dx`. -/
theorem density_constant (hc : 0 < c) (hρ : ∀ x, ρ x ∈ Icc c C) (p : ℝ≥0∞) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Sobolev.Domain 3 → E,
      eLpNorm f p (densityMeasure ρ) ≤ K * eLpNorm f p volume := by
  by_cases hp : p = ⊤
  · subst hp
    refine ⟨1,ENNReal.one_ne_top,fun f => ?_⟩
    rw [one_mul,density_norm_top hc fun x => (hρ x).1]
  · exact ⟨ENNReal.ofReal C ^ (1 / p.toReal),
      ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
        ENNReal.ofReal_ne_top,fun f =>
      (density_norm hp (fun x => (hρ x).1) (fun x => (hρ x).2) f).2⟩

/-- **Lemma** `st:fd180-3:running-norm`, for a continuous path of classes in `L^p(dx)`. -/
theorem running_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hc : 0 < c) (hρ : ∀ x, ρ x ∈ Icc c C) {S : ℝ}
    {V : ℝ → Lp E p (volume : Measure (Sobolev.Domain 3))} (hV : ContinuousOn V (Icc 0 S)) :
    let v : ℝ → ℝ≥0∞ := fun t => eLpNorm (V t) p (densityMeasure ρ)
    (∀ t ∈ Icc 0 S, v t < ⊤) ∧ (∃ K : ℝ≥0, ∀ t ∈ Icc 0 S, v t ≤ K) ∧
    ContinuousOn (fun t => (v t).toReal) (Icc 0 S) ∧
    (∀ s ∈ Icc 0 S, ∃ t ∈ Icc 0 s, IsMaxOn (fun t => (v t).toReal) (Icc 0 s) t ∧
      (runningNorm v s).toReal = (v t).toReal) ∧
    (∀ s ∈ Icc 0 S, runningNorm v s < ⊤) ∧
    ContinuousOn (fun s => (runningNorm v s).toReal) (Icc 0 S) := by
  intro v
  have hp : 1 ≤ p := Fact.out
  obtain ⟨K,hK,hn⟩ := density_constant (E := E) hc hρ p
  have hf (t : ℝ) : v t < ⊤ :=
    (hn _).trans_lt (ENNReal.mul_lt_top hK.lt_top (Lp.eLpNorm_lt_top (V t)))
  have hv : ContinuousOn v (Icc 0 S) := by
    refine norm_continuous hp (fun t _ => (Lp.stronglyMeasurable (V t)).aestronglyMeasurable)
      (fun t _ => hf t) fun t ht => ?_
    have h := ENNReal.Tendsto.const_mul (tendsto_iff_edist_tendsto_0.mp (hV t ht)) (.inr hK)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun s => ?_
    change _ ≤ K * edist (V s) (V t)
    rw [Lp.edist_def]
    exact hn _
  have real {w : ℝ → ℝ≥0∞} (hw : ContinuousOn w (Icc 0 S)) (hf : ∀ t ∈ Icc 0 S, w t < ⊤) :
      ContinuousOn (fun t => (w t).toReal) (Icc 0 S) :=
    ENNReal.continuousOn_toReal.comp hw fun t ht => (hf t ht).ne
  have hmax (s : ℝ) (hs : s ∈ Icc 0 S) :=
    runningNorm_max hs.1 (hv.mono (Icc_subset_Icc_right hs.2))
  have hr (s : ℝ) (hs : s ∈ Icc 0 S) : runningNorm v s < ⊤ := by
    obtain ⟨t,-,-,he⟩ := hmax s hs
    exact he ▸ hf t
  refine ⟨fun t _ => hf t,?_,real hv fun t _ => hf t,fun s hs => ?_,hr,
    real (runningNorm_continuous hv) hr⟩
  · obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (real hv fun t _ => hf t)
    refine ⟨M.toNNReal,fun t ht => ?_⟩
    rw [← ENNReal.ofReal_toReal (hf t).ne]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM t ht))
  · obtain ⟨t,ht,hm,he⟩ := hmax s hs
    exact ⟨t,ht,fun r hr => ENNReal.toReal_mono (hf t).ne (hm hr),congrArg ENNReal.toReal he⟩

end Density

end Curvature.LowReference.TimeWindow
