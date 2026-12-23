import Curvature.ProductSlab.Completed.FaceFields
import Curvature.ProductSlab.Completed.LevelTrace

/-!
# Traces of local `H¹` classes on the faces

For `st:fd160-1:face-limit`. Let smooth functions on the open strip converge to h in `H¹(dt dx)` on
the relatively compact interior cylinders. By the trace estimate their restrictions to a face are
Cauchy in `L²_loc(dν_H)` on its interior `{w = c, r < t < r'}`. The limit is the same for every
such sequence. This is the trace of h, and it is unique almost everywhere, also when the face has
sections of infinite area. The caps of the face are null sets.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Wave (Point dx)
open Wave.Normal

section Local

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α} {F : ℕ → α → ℂ}
  {u v : α → ℂ}

theorem square_limit_unique (hF : ∀ j, AEStronglyMeasurable (F j) μ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (h₁ : Tendsto (fun j => eLpNorm (fun x => F j x - u x) 2 μ) atTop (𝓝 0))
    (h₂ : Tendsto (fun j => eLpNorm (fun x => F j x - v x) 2 μ) atTop (𝓝 0)) : u =ᵐ[μ] v := by
  have h : eLpNorm (fun x => u x - v x) 2 μ = 0 := by
    have hl := h₂.add h₁
    rw [add_zero] at hl
    refine le_antisymm (ge_of_tendsto' hl fun j => ?_) zero_le
    have he : (fun x => u x - v x) = (fun x => F j x - v x) - fun x => F j x - u x :=
      funext fun x => (sub_sub_sub_cancel_left _ _ _).symm
    rw [he]
    exact eLpNorm_sub_le ((hF j).sub hv) ((hF j).sub hu) one_le_two
  filter_upwards [(eLpNorm_eq_zero_iff (hu.sub hv) two_ne_zero).mp h] with x hx
  exact sub_eq_zero.mp hx

/-- Sequences which are Cauchy in `L²` on an increasing sequence of sets have a common limit. -/
theorem local_square_limit (hE : ∀ n, MeasurableSet (E n)) (hm : Monotone E)
    (hF : ∀ n j, MemLp (F j) 2 (μ.restrict (E n))) (hc : ∀ n, Tendsto (fun p : ℕ × ℕ =>
      eLpNorm (fun x => F p.1 x - F p.2 x) 2 (μ.restrict (E n))) atTop (𝓝 0)) :
    ∃ u : α → ℂ, ∀ n, MemLp u 2 (μ.restrict (E n)) ∧
      Tendsto (fun j => eLpNorm (fun x => F j x - u x) 2 (μ.restrict (E n))) atTop (𝓝 0) := by
  classical
  choose g hg hl using fun n => cauchy_volume (hF n) (hc n)
  have hgm (m n : ℕ) (h : m ≤ n) : ∀ᵐ x ∂μ, x ∈ E m → g n x = g m x := by
    have hr : μ.restrict (E m) ≤ μ.restrict (E n) := Measure.restrict_mono_set μ (hm h)
    refine (ae_restrict_iff' (hE m)).mp (square_limit_unique (fun j => (hF m j).1)
      ((hg n).1.mono_measure hr) (hg m).1 ?_ (hl m))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hl n) (fun _ => zero_le)
      fun j => eLpNorm_mono_measure _ hr
  let u (x : α) : ℂ := if h : ∃ n, x ∈ E n then g (Nat.find h) x else 0
  have hu (n : ℕ) : u =ᵐ[μ.restrict (E n)] g n := by
    refine (ae_restrict_iff' (hE n)).mpr ?_
    filter_upwards [ae_all_iff.mpr fun m : ℕ => ae_all_iff.mpr fun h : m ≤ n => hgm m n h]
      with x hx hn
    have h : ∃ n, x ∈ E n := ⟨n,hn⟩
    change (if h : ∃ n, x ∈ E n then g (Nat.find h) x else 0) = _
    rw [dif_pos h]
    exact (hx _ (Nat.find_min' h hn) (Nat.find_spec h)).symm
  refine ⟨u,fun n => ⟨(hg n).ae_eq (hu n).symm,(hl n).congr fun j => eLpNorm_congr_ae ?_⟩⟩
  filter_upwards [hu n] with x hx
  rw [hx]

end Local

section Cylinders

theorem cylinder_open {a b c d : ℝ} (R : ℝ) (hc : a < c) (hd : d < b) :
    Icc c d ×ˢ ball (0 : Space) R ⊆ openStrip a b :=
  Set.prod_mono (fun _ ht => ⟨hc.trans_le ht.1,ht.2.trans_lt hd⟩) (subset_univ _)

variable {a b : ℝ} {f f' : ℕ → ℝ × Space → ℂ} {h h' : ℝ × Space → ℂ}
  {P P' : Fin 4 → ℝ × Space → ℂ}

theorem H1Limit.measurable (l : H1Limit a b f h P) {c d : ℝ} (R : ℝ) (hc : a < c) (hd : d < b) :
    AEStronglyMeasurable h (volume.restrict (Icc c d ×ˢ ball 0 R)) ∧
      ∀ i, AEStronglyMeasurable (P i) (volume.restrict (Icc c d ×ˢ ball 0 R)) := by
  have hs := Measure.restrict_mono_set (volume : Measure (ℝ × Space)) (cylinder_open R hc hd)
  exact ⟨((l.weak 0).source.aestronglyMeasurable).mono_measure hs,
    fun i => ((l.weak i).target.aestronglyMeasurable).mono_measure hs⟩

theorem open_measurable {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (openStrip a b)) {c d : ℝ}
    (R : ℝ) (hc : a < c) (hd : d < b) (v : ℝ × Space) :
    AEStronglyMeasurable f (volume.restrict (Icc c d ×ˢ ball 0 R)) ∧
      AEStronglyMeasurable (fun z => fderiv ℝ f z v) (volume.restrict (Icc c d ×ˢ ball 0 R)) := by
  have ho := cylinder_open R hc hd
  have hm := cylinder_measurable c d R
  exact ⟨(hf.continuousOn.mono ho).aestronglyMeasurable hm,
    ((((hf.continuousOn_fderiv_of_isOpen (openStrip a b).isOpen (by simp)).clm_apply
      continuousOn_const)).mono ho).aestronglyMeasurable hm⟩

/-- The differences of two sequences with the same limit tend to zero in `H¹` on the cylinders. -/
theorem H1Limit.difference (l : H1Limit a b f h P) (l' : H1Limit a b f' h P')
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (openStrip a b))
    (hf' : ∀ j, ContDiffOn ℝ ∞ (f' j) (openStrip a b)) {c d : ℝ} (R : ℝ) (hc : a < c)
    (hd : d < b) (i : Fin 4) : Tendsto (fun p : ℕ × ℕ =>
      eLpNorm (fun z => f p.1 z - f' p.2 z) 2 (volume.restrict (Icc c d ×ˢ ball 0 R)) +
        eLpNorm (fun z => fderiv ℝ (fun z => f p.1 z - f' p.2 z) z (direction (d := 3) i)) 2
          (volume.restrict (Icc c d ×ˢ ball 0 R))) atTop (𝓝 0) := by
  set μ := (volume : Measure (ℝ × Space)).restrict (Icc c d ×ˢ ball 0 R) with hμ
  have ho := cylinder_open R hc hd
  have hP : P i =ᵐ[μ] P' i :=
    ae_restrict_of_ae_restrict_of_subset ho ((l.weak i).unique (l'.weak i))
  have h₁ := ((l.value c d R hc hd).comp tendsto_fst).add ((l'.value c d R hc hd).comp tendsto_snd)
  have h₂ := ((l.first i c d R hc hd).comp tendsto_fst).add
    ((l'.first i c d R hc hd).comp tendsto_snd)
  have h₃ := h₁.add h₂
  rw [prod_atTop_atTop_eq,add_zero,add_zero] at h₃
  have hm := l.measurable R hc hd
  have hm' := l'.measurable R hc hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃ (fun _ => zero_le)
    fun p => add_le_add ?_ ?_
  · have he : (fun z => f p.1 z - f' p.2 z) = (fun z => f p.1 z - h z) - fun z => f' p.2 z - h z :=
      funext fun z => (sub_sub_sub_cancel_right _ _ _).symm
    rw [he]
    exact eLpNorm_sub_le ((open_measurable (hf _) R hc hd 0).1.sub hm.1)
      ((open_measurable (hf' _) R hc hd 0).1.sub hm.1) one_le_two
  · let e := direction (d := 3) i
    have he : (fun z => fderiv ℝ (fun z => f p.1 z - f' p.2 z) z e) =ᵐ[μ]
        (fun z => fderiv ℝ (f p.1) z e - P i z) - fun z => fderiv ℝ (f' p.2) z e - P' i z := by
      filter_upwards [hP,ae_restrict_mem (cylinder_measurable c d R)] with z hz hq
      have hn := (openStrip a b).isOpen.mem_nhds (ho hq)
      rw [fderiv_fun_sub (((hf p.1).contDiffAt hn).differentiableAt (by simp))
        (((hf' p.2).contDiffAt hn).differentiableAt (by simp)),Pi.sub_apply,hz]
      exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_sub_le ((open_measurable (hf _) R hc hd e).2.sub (hm.2 i))
      ((open_measurable (hf' _) R hc hd e).2.sub (hm'.2 i)) one_le_two

/-- The limit in `H¹` depends only on the class of the function. -/
theorem H1Limit.open_congr (l : H1Limit a b f h P) (he : h =ᵐ[volume.restrict (openStrip a b)] h') :
    H1Limit a b f h' P := by
  refine ⟨fun i => (l.weak i).congr he .rfl,fun c d r hc hd => ?_,l.first⟩
  refine (l.value c d r hc hd).congr fun j => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (cylinder_open r hc hd) he] with z hz
  rw [hz]

end Cylinders

variable {S : ℝ} {D : Data S} {W : Window S}

namespace Face

variable (H : Face D W)

/-- The part of the window over the cylinder `[c,d] × B(0,R)`. -/
def part (W : Window S) (c d R : ℝ) : Set (W.J × Space) := incl ⁻¹' (Icc c d ×ˢ ball 0 R)

theorem part_measurable (c d R : ℝ) : MeasurableSet (part W c d R) :=
  (cylinder_measurable c d R).preimage incl_continuous.measurable

/-- The space `L²_loc(dν_H)` on the interior of the face. -/
def LocalSquare {F : Type*} [NormedAddCommGroup F] (u : W.J × Space → F) : Prop :=
  ∀ c d R : ℝ, H.r < c → d < H.r' → MemLp u 2 (H.measure.restrict (part W c d R))

/-- Convergence in `L²_loc(dν_H)` on the interior of the face. -/
def LocalLimit {E : Type*} [NormedAddCommGroup E] (F : ℕ → W.J × Space → E)
    (u : W.J × Space → E) : Prop :=
  ∀ c d R : ℝ, H.r < c → d < H.r' → Tendsto (fun j => eLpNorm (fun q => F j q - u q) 2
    (H.measure.restrict (part W c d R))) atTop (𝓝 0)

/-- u is the trace on the face of the local `H¹` class of h: there are smooth functions on the open
strip which converge to h in `H¹(dt dx)` on the interior cylinders, and the restrictions of every
such sequence converge to u in `L²_loc(dν_H)` on the interior of the face. -/
structure IsTrace (h : ℝ × Space → ℂ) (u : W.J × Space → ℂ) : Prop where
  square : H.LocalSquare u
  approx : ∃ f P, (∀ j, ContDiffOn ℝ ∞ (f j) (openStrip W.a W.b)) ∧ H1Limit W.a W.b f h P
  limit : ∀ f P, (∀ j, ContDiffOn ℝ ∞ (f j) (openStrip W.a W.b)) → H1Limit W.a W.b f h P →
    H.LocalLimit (fun j q => f j (incl q)) u

/-- The interior of the face is exhausted by the parts over cylinders. -/
def core (n : ℕ) : Set (W.J × Space) := part W (H.r + 1 / (n + 1)) (H.r' - 1 / (n + 1)) n

theorem core_measurable (n : ℕ) : MeasurableSet (H.core n) := part_measurable _ _ _

theorem core_mono : Monotone H.core := fun m n h => by
  have h₁ : (1:ℝ) / (n + 1) ≤ 1 / (m + 1) := Nat.one_div_le_one_div h
  exact preimage_mono (Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith))
    (ball_subset_ball (Nat.cast_le.mpr h)))

theorem core_exhaust {c d : ℝ} (R : ℝ) (hc : H.r < c) (hd : d < H.r') :
    ∃ n, part W c d R ⊆ H.core n := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt (sub_pos.mpr hd)
  obtain ⟨m,hm⟩ := exists_nat_ge R
  let n := max k (max l m)
  have h₁ : (1:ℝ) / (n + 1) ≤ 1 / (k + 1) := Nat.one_div_le_one_div (le_max_left _ _)
  have h₂ : (1:ℝ) / (n + 1) ≤ 1 / (l + 1) :=
    Nat.one_div_le_one_div ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : (m:ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨n,preimage_mono (Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith))
    (ball_subset_ball (hm.trans h₃)))⟩

theorem core_bounds (n : ℕ) : H.r < H.r + 1 / ((n:ℝ) + 1) ∧ H.r' - 1 / ((n:ℝ) + 1) < H.r' :=
  ⟨lt_add_of_pos_right _ Nat.one_div_pos_of_nat,sub_lt_self _ Nat.one_div_pos_of_nat⟩

/-- Almost every point of the face lies in its interior. -/
theorem ae_core : ∀ᵐ q ∂H.measure, ∃ n, q ∈ H.core n := by
  have h (s : ℝ) : ∀ᵐ q ∂H.measure, q.1.val ≠ s :=
    measure_eq_zero_iff_ae_notMem.mp (H.measure_time s)
  filter_upwards [H.measure_mem,h H.r,h H.r'] with q hq h₁ h₂
  have h₃ : H.r < q.1.val := lt_of_le_of_ne hq.2.1 h₁.symm
  have h₄ : q.1.val < H.r' := lt_of_le_of_ne hq.2.2 h₂
  obtain ⟨n,hn⟩ := H.core_exhaust (‖q.2‖ + 1) h₃ h₄
  exact ⟨n,hn ⟨⟨le_rfl,le_rfl⟩,mem_ball_zero_iff.mpr (lt_add_one _)⟩⟩

theorem ae_of_core {p : W.J × Space → Prop} (h : ∀ n, ∀ᵐ q ∂H.measure.restrict (H.core n), p q) :
    ∀ᵐ q ∂H.measure, p q := by
  filter_upwards [H.ae_core,ae_all_iff.mpr fun n => (ae_restrict_iff' (H.core_measurable n)).mp
    (h n)] with q ⟨n,hn⟩ hq using hq n hn

/-- The parts of the face over bounded cylinders have finite measure. -/
theorem part_finite (c d R : ℝ) : H.measure (part W c d R) < ⊤ := by
  have hK : IsCompact (incl ⁻¹' (Icc c d ×ˢ closedBall 0 R) : Set (W.J × Space)) :=
    incl_closed.isCompact_preimage (isCompact_Icc.prod (isCompact_closedBall _ _))
  exact (measure_mono (preimage_mono (Set.prod_mono Subset.rfl ball_subset_closedBall))).trans_lt
    ((Measure.restrict_apply_le _ _).trans_lt (H.levels_finite hK H.c))

variable {H} {f f' : ℕ → ℝ × Space → ℂ} {h h' : ℝ × Space → ℂ} {u u' : W.J × Space → ℂ}
  {P P' : Fin 4 → ℝ × Space → ℂ}

/-- A function which is continuous in the open strip is locally square integrable on the interior of
the face. -/
theorem open_square {E : Type*} [NormedAddCommGroup E] {F : W.J × Space → E}
    (hF : ContinuousOn F (incl ⁻¹' openStrip W.a W.b)) : H.LocalSquare F := by
  intro c d R hc hd
  let K : Set (W.J × Space) := incl ⁻¹' (Icc c d ×ˢ closedBall 0 R)
  have hK : IsCompact K :=
    incl_closed.isCompact_preimage (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hKr : Icc c d ×ˢ closedBall (0 : Space) R ⊆ openStrip H.r H.r' :=
    Set.prod_mono (fun _ ht => ⟨hc.trans_le ht.1,ht.2.trans_lt hd⟩) (subset_univ _)
  have hs : part W c d R ⊆ K := preimage_mono (Set.prod_mono Subset.rfl ball_subset_closedBall)
  have hcont : ContinuousOn F K := hF.mono (preimage_mono (hKr.trans H.open_sub))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (H.measure.restrict (part W c d R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact H.part_finite c d R⟩
  refine MemLp.of_bound ((hcont.mono hs).aestronglyMeasurable (part_measurable c d R)) B ?_
  filter_upwards [ae_restrict_mem (part_measurable c d R)] with q hq using hB q (hs hq)

theorem open_incl {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (openStrip W.a W.b)) :
    H.LocalSquare fun q => f (incl q) :=
  open_square (hf.continuousOn.comp incl_continuous.continuousOn fun _ hq => hq)

/-- The restrictions of two approximating sequences have differences tending to zero. -/
theorem trace_difference (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (openStrip W.a W.b))
    (hf' : ∀ j, ContDiffOn ℝ ∞ (f' j) (openStrip W.a W.b)) (l : H1Limit W.a W.b f h P)
    (l' : H1Limit W.a W.b f' h P') {c d : ℝ} (R : ℝ) (hc : H.r < c) (hd : d < H.r') :
    Tendsto (fun p : ℕ × ℕ => eLpNorm (fun q : W.J × Space => f p.1 (incl q) - f' p.2 (incl q)) 2
      (H.measure.restrict (part W c d R))) atTop (𝓝 0) := by
  obtain ⟨C,hC,c',d',R',hc',hd',hb⟩ := D.trace_bound W R (H.window_a.trans_lt hc)
    (hd.trans_le H.window_b)
  have h₁ := ENNReal.Tendsto.const_mul (a := C) (l.difference l' hf hf' R' hc' hd' 0) (.inr hC)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun p => ?_
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_measure Measure.restrict_le_self _)).trans
    (hb H H.c (fun z => f p.1 z - f' p.2 z) ((hf p.1).sub (hf' p.2)))

/-- The restrictions of an approximating sequence converge to the trace. -/
theorem exists_trace (H : Face D W) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (openStrip W.a W.b))
    (l : H1Limit W.a W.b f h P) : ∃ u, H.IsTrace h u := by
  obtain ⟨u,hu⟩ := local_square_limit (μ := H.measure) (F := fun j q => f j (incl q))
    H.core_measurable H.core_mono
    (fun n j => open_incl (hf j) _ _ _ (H.core_bounds n).1 (H.core_bounds n).2)
    fun n => trace_difference hf hf l l _ (H.core_bounds n).1 (H.core_bounds n).2
  have hm {c d : ℝ} (R : ℝ) (hc : H.r < c) (hd : d < H.r') :
      ∃ n, H.measure.restrict (part W c d R) ≤ H.measure.restrict (H.core n) := by
    obtain ⟨n,hn⟩ := H.core_exhaust R hc hd
    exact ⟨n,Measure.restrict_mono_set _ hn⟩
  have hs : H.LocalSquare u := fun c d R hc hd => by
    obtain ⟨n,hn⟩ := hm R hc hd
    exact (hu n).1.mono_measure hn
  refine ⟨u,hs,⟨f,P,hf,l⟩,fun f' P' hf' l' c d R hc hd => ?_⟩
  obtain ⟨n,hn⟩ := hm R hc hd
  have h₁ : Tendsto (fun j => eLpNorm (fun q => f j (incl q) - u q) 2
      (H.measure.restrict (part W c d R))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu n).2 (fun _ => zero_le)
      fun j => eLpNorm_mono_measure _ hn
  have hdiag : Tendsto (fun j : ℕ => (j,j)) atTop (atTop : Filter (ℕ × ℕ)) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  have h₂ := ((trace_difference hf' hf l' l R hc hd).comp hdiag).add h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
    fun j => ?_
  have he : (fun q : W.J × Space => f' j (incl q) - u q) =
      (fun q => f' j (incl q) - f j (incl q)) + fun q => f j (incl q) - u q :=
    funext fun q => (sub_add_sub_cancel _ _ _).symm
  have m (g : ℝ × Space → ℂ) (hg : ContDiffOn ℝ ∞ g (openStrip W.a W.b)) :=
    (open_incl (H := H) hg c d R hc hd).1
  beta_reduce
  rw [he]
  exact eLpNorm_add_le ((m _ (hf' j)).sub (m _ (hf j))) ((m _ (hf j)).sub (hs c d R hc hd).1)
    one_le_two

/-- The trace is unique almost everywhere on the face. -/
theorem IsTrace.unique (k : H.IsTrace h u) (k' : H.IsTrace h u') : u =ᵐ[H.measure] u' := by
  obtain ⟨f,P,hf,l⟩ := k.approx
  refine H.ae_of_core fun n => ?_
  have hb := H.core_bounds n
  exact square_limit_unique (fun j => (open_incl (hf j) _ _ _ hb.1 hb.2).1)
    (k.square _ _ _ hb.1 hb.2).1 (k'.square _ _ _ hb.1 hb.2).1 (k.limit f P hf l _ _ _ hb.1 hb.2)
    (k'.limit f P hf l _ _ _ hb.1 hb.2)

/-- The trace depends only on the class of h. -/
theorem IsTrace.congr (k : H.IsTrace h u) (he : h =ᵐ[volume.restrict (openStrip W.a W.b)] h') :
    H.IsTrace h' u := by
  obtain ⟨f,P,hf,l⟩ := k.approx
  exact ⟨k.square,⟨f,P,hf,l.open_congr he⟩,fun f P hf l => k.limit f P hf (l.open_congr he.symm)⟩

end Face
end Curvature.ProductSlab
