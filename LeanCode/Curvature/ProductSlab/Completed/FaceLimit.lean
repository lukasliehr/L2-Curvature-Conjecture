import Curvature.ProductSlab.Completed.FaceGradient

/-!
# Face traces and their tangential derivatives under completion

`st:fd160-1:face-limit`. Let a sequence of smooth arrays on the open strip converge in `H¹(dt dx)`
on the interior cylinders. On every face the restrictions converge in `L²_loc(dν_H)` to the trace,
which depends only on the class of the limit. If the derivative pairs `(∇_P,ℓ)` are square
integrable and uniformly Cauchy over all faces, then they converge uniformly over all faces to the
weak derivative pairs of the traces. For a smooth representative these are the classical ones.
Arrays are finite families with the Euclidean norm of the entries, and ℂ is the case of one entry.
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

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Square

variable {α E ι : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  {G : ℕ → α → E} {g : α → E} [Fintype ι]

/-- Completeness of `L²` for functions with values in a Banach space. -/
theorem complete_square [CompleteSpace E] (hG : ∀ j, MemLp (G j) 2 μ)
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

theorem error_split (hG : ∀ j, MemLp (G j) 2 μ) (hg : MemLp g 2 μ) (j k : ℕ) :
    eLpNorm (fun x => G j x - g x) 2 μ ≤
      eLpNorm (fun x => G j x - G k x) 2 μ + eLpNorm (fun x => G k x - g x) 2 μ := by
  have he : (fun x => G j x - g x) = (fun x => G j x - G k x) + fun x => G k x - g x :=
    funext fun x => (sub_add_sub_cancel _ _ _).symm
  rw [he]
  exact eLpNorm_add_le ((hG j).1.sub (hG k).1) ((hG k).1.sub hg.1) one_le_two

theorem entries_sum (x : EuclideanSpace ℂ ι) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

theorem entries_measurable {x : α → EuclideanSpace ℂ ι}
    (h : ∀ i, AEStronglyMeasurable (fun q => x q i) μ) : AEStronglyMeasurable x μ :=
  (PiLp.continuous_toLp 2 fun _ : ι => ℂ).comp_aestronglyMeasurable
    (aemeasurable_pi_lambda _ fun i => (h i).aemeasurable).aestronglyMeasurable

theorem entries_square {x : α → EuclideanSpace ℂ ι}
    (h : ∀ i, AEStronglyMeasurable (fun q => x q i) μ) :
    eLpNorm x 2 μ ≤ ∑ i, eLpNorm (fun q => x q i) 2 μ := by
  refine (eLpNorm_mono_real (g := fun q => ∑ i, ‖x q i‖) fun q => entries_sum _).trans ?_
  have hs : (fun q => ∑ i, ‖x q i‖) = ∑ i, fun q => ‖x q i‖ :=
    funext fun q => (Finset.sum_apply q Finset.univ fun i q => ‖x q i‖).symm
  rw [hs]
  refine (eLpNorm_sum_le (fun i _ => (h i).norm) one_le_two).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _

end Square

variable {S : ℝ} {D : Data S} {W : Window S} {ι : Type*} [Fintype ι]

namespace Face

variable (H : Face D W)

/-- The values of an array of functions on the strip at the points of the window. -/
def values (f : ι → ℝ × Space → ℂ) (q : W.J × Space) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => f i (incl q)

/-- The components of the section gradients `∇_Pf_i` in the frame of the leaves. -/
def gradArray (f : ι → ℝ × Space → ℂ) (q : W.J × Space) : EuclideanSpace ℂ (ι × Fin 3) :=
  WithLp.toLp 2 fun a => H.gradOf (f a.1) a.2 q

/-- The derivatives `ℓf_i`. -/
def rayValues (f : ι → ℝ × Space → ℂ) (q : W.J × Space) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => H.rayOf (f i) q

variable {H} {h h₀ : ℝ × Space → ℂ} {u u' V : W.J × Space → ℂ} {U : Fin 3 → W.J × Space → ℂ}

theorem IsTrace.congr_ae (k : H.IsTrace h u) (hu : u =ᵐ[H.measure] u') : H.IsTrace h u' := by
  refine ⟨fun c d R hc hd => (k.square c d R hc hd).ae_eq (ae_restrict_of_ae hu),k.approx,
    fun f P hf l c d R hc hd => (k.limit f P hf l c d R hc hd).congr fun j =>
      eLpNorm_congr_ae ?_⟩
  filter_upwards [ae_restrict_of_ae hu] with q hq
  rw [hq]

/-- The trace of a smooth function is its restriction. -/
theorem smooth_trace (H : Face D W) (hs : ContDiffOn ℝ ∞ h₀ (openStrip W.a W.b))
    (he : h =ᵐ[volume.restrict (openStrip W.a W.b)] h₀) : H.IsTrace h fun q => h₀ (incl q) := by
  have hl : H1Limit W.a W.b (fun _ => h₀) h₀
      (fun i z => fderiv ℝ h₀ z (direction (d := 3) i)) := by
    refine ⟨fun i => Sobolev.hasWeakDeriv_of_contDiffOn (hs.of_le (by simp)) _,
      fun c d r _ _ => ?_,fun i c d r _ _ => ?_⟩ <;>
    · simp only [sub_self]
      rw [eLpNorm_zero']
      exact tendsto_const_nhds
  obtain ⟨u,hu⟩ := H.exists_trace (fun _ => hs) hl
  refine IsTrace.congr (hu.congr_ae (H.ae_of_core fun n => ?_)) he.symm
  obtain ⟨hc,hd⟩ := H.core_bounds n
  have h₁ := tendsto_nhds_unique tendsto_const_nhds (hu.limit _ _ (fun _ => hs) hl _ _ n hc hd)
  have h₂ := (eLpNorm_eq_zero_iff ((open_incl hs _ _ _ hc hd).1.sub (hu.square _ _ _ hc hd).1)
    two_ne_zero).mp h₁
  filter_upwards [h₂] with q hq
  exact (sub_eq_zero.mp hq).symm

/-- `st:fd160-1:face-limit`, last statement. If h is represented by a smooth function in the open
strip, the trace and its weak derivatives are the classical ones. -/
theorem smooth_representative (hs : ContDiffOn ℝ ∞ h₀ (openStrip W.a W.b))
    (he : h =ᵐ[volume.restrict (openStrip W.a W.b)] h₀) (k : H.IsTrace h u) :
    (u =ᵐ[H.measure] fun q => h₀ (incl q)) ∧ (H.IsGradient u U V →
      (∀ k, U k =ᵐ[H.measure] H.gradOf h₀ k) ∧ V =ᵐ[H.measure] H.rayOf h₀) := by
  have hu := k.unique (H.smooth_trace hs he)
  exact ⟨hu,fun g => (g.congr hu (fun _ => .rfl) .rfl).unique (H.classical_gradient hs)⟩

/-- The weak pairing with a smooth compactly supported section tangent field X. -/
theorem IsGradient.section_pairing (g : H.IsGradient u U V) (X : H.Field)
    (hX : ∀ᵐ q ∂H.measure, ∑ k, H.normalComp k q * X.comp k (incl q) = 0) :
    ∫ q, ∑ k, X.comp k (incl q) • U k q ∂H.measure = -∫ q, X.divergence q • u q ∂H.measure := by
  rw [← g.pairing X]
  refine integral_congr_ae ?_
  filter_upwards [hX] with q hq
  simp only [pair,smul_add,Finset.sum_add_distrib,smul_smul,← Finset.sum_smul]
  rw [Finset.sum_congr rfl fun k _ => mul_comm (X.comp k (incl q)) (H.normalComp k q),hq,zero_smul,
    add_zero]

variable (H) in
/-- The components of the normal N as functions on the strip. -/
def normalAt (k : Fin 3) (z : ℝ × Space) : ℝ :=
  -(D.frameD k H.phaseAt z) * (D.lapseAt z / timeD W.a W.b H.phaseAt z)

theorem normalAt_incl (k : Fin 3) (q : W.J × Space) :
    H.normalAt k (incl q) = H.normalComp k q := by
  have h₁ := (D.n_pos W q).ne'
  have h₂ := (H.null.b_pos q).ne'
  rw [normalAt,H.phase_timeD,H.phase_frameD,D.lapseAt_eq W]
  field_simp

theorem normalAt_smooth (k : Fin 3) :
    ContDiffOn ℝ ∞ (H.normalAt k) (Wave.Normal.strip W.a W.b) := by
  refine (Framed.frameD_smooth H.phaseAt_smooth k).neg.mul ((D.lapseAt_smooth W).div
    (timeD_smooth H.phaseAt_smooth) fun z hz => ?_)
  have h := H.phase_timeD (⟨z.1,hz.1⟩,z.2)
  have he : timeD W.a W.b H.phaseAt z = _ := h
  rw [he]
  exact mul_ne_zero (D.n_pos W _).ne' (inv_ne_zero (H.null.b_pos _).ne')

/-- The field `ψℓ` for a test function ψ on the interior of the face. -/
def generatorField (H : Face D W) {ψ : ℝ × Space → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openStrip H.r H.r') : H.Field where
  comp k z := ψ z • H.normalAt k z
  smooth k := cut_contDiff (openStrip W.a W.b).isOpen hψ (hs.trans H.open_sub)
    ((H.normalAt_smooth k).mono openStrip_subset)
  compact k := HasCompactSupport.intro hc.isCompact fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  support k := (tsupport_le (isClosed_tsupport ψ) fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]).trans hs

/-- The weak pairing with the field `ψℓ`. -/
theorem IsGradient.ray_pairing (g : H.IsGradient u U V) {ψ : ℝ × Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openStrip H.r H.r') :
    ∫ q, ψ (incl q) • V q ∂H.measure =
      -∫ q, (H.generatorField hψ hc hs).divergence q • u q ∂H.measure := by
  rw [← g.pairing (H.generatorField hψ hc hs)]
  refine integral_congr_ae ?_
  filter_upwards [g.tangent] with q hq
  have h (k) : (H.generatorField hψ hc hs).comp k (incl q) = ψ (incl q) * H.normalComp k q :=
    congrArg (ψ (incl q) * ·) (H.normalAt_incl k q)
  simp only [pair,h,smul_add,Finset.sum_add_distrib,mul_smul,← Finset.smul_sum]
  rw [hq,smul_zero,zero_add]
  simp only [smul_smul,← Finset.sum_smul]
  rw [show ∑ k, H.normalComp k q * H.normalComp k q = 1 by
    simpa only [pow_two] using H.normalComp_unit q,mul_one]

end Face

variable {f : ℕ → ι → ℝ × Space → ℂ} {h : ι → ℝ × Space → ℂ} {P : ι → Fin 4 → ℝ × Space → ℂ}

/-- `st:fd160-1:face-limit`, first statement. The restrictions of the smooth arrays `f_j` converge
in `L²_loc(dν_H)` on the interior of every face to the trace of the class of h. -/
theorem Face.exists_traces (H : Face D W)
    (hf : ∀ j i, ContDiffOn ℝ ∞ (f j i) (openStrip W.a W.b))
    (l : ∀ i, H1Limit W.a W.b (fun j => f j i) (h i) (P i)) :
    ∃ u : W.J × Space → EuclideanSpace ℂ ι, H.LocalSquare u ∧
      H.LocalLimit (fun j => Face.values (f j)) u ∧ ∀ i, H.IsTrace (h i) fun q => u q i := by
  choose u hu using fun i => H.exists_trace (fun j => hf j i) (l i)
  let w (q : W.J × Space) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => u i q
  have hm (c d R : ℝ) (hc : H.r < c) (hd : d < H.r') (i) :
      AEStronglyMeasurable (fun q => w q i) (H.measure.restrict (Face.part W c d R)) :=
    ((hu i).square c d R hc hd).1
  refine ⟨w,fun c d R hc hd => ⟨entries_measurable (hm c d R hc hd),?_⟩,fun c d R hc hd => ?_,hu⟩
  · exact (entries_square (hm c d R hc hd)).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ => ((hu i).square c d R hc hd).2)
  · have h₁ := tendsto_finsetSum Finset.univ fun i _ =>
      (hu i).limit _ _ (fun j => hf j i) (l i) c d R hc hd
    rw [Finset.sum_const_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
      fun j => ?_
    exact entries_square fun i => (Face.open_incl (hf j i) c d R hc hd).1.sub (hm c d R hc hd i)

/-- `st:fd160-1:face-limit`, second statement. If the derivative pairs of the smooth arrays are
square integrable on every face and uniformly Cauchy over all faces, then the traces have square
integrable weak derivative pairs and the smooth pairs converge to them uniformly over the faces. -/
theorem Data.face_limit (hf : ∀ j i, ContDiffOn ℝ ∞ (f j i) (openStrip W.a W.b))
    (l : ∀ i, H1Limit W.a W.b (fun j => f j i) (h i) (P i))
    (hs : ∀ j (H : Face D W), MemLp (H.gradArray (f j)) 2 H.measure ∧
      MemLp (H.rayValues (f j)) 2 H.measure)
    (hc : Tendsto (fun p : ℕ × ℕ => ⨆ H : Face D W,
      (eLpNorm (fun q => H.gradArray (f p.1) q - H.gradArray (f p.2) q) 2 H.measure +
        eLpNorm (fun q => H.rayValues (f p.1) q - H.rayValues (f p.2) q) 2 H.measure))
      atTop (𝓝 0)) {u : Face D W → W.J × Space → EuclideanSpace ℂ ι}
    (hu : ∀ (H : Face D W) i, H.IsTrace (h i) fun q => u H q i) :
    ∃ (U : Face D W → W.J × Space → EuclideanSpace ℂ (ι × Fin 3))
      (V : Face D W → W.J × Space → EuclideanSpace ℂ ι),
      (∀ H : Face D W, MemLp (U H) 2 H.measure ∧ MemLp (V H) 2 H.measure) ∧
      (∀ (H : Face D W) i,
        H.IsGradient (fun q => u H q i) (fun k q => U H q (i,k)) fun q => V H q i) ∧
      Tendsto (fun j => ⨆ H : Face D W,
        (eLpNorm (fun q => H.gradArray (f j) q - U H q) 2 H.measure +
          eLpNorm (fun q => H.rayValues (f j) q - V H q) 2 H.measure)) atTop (𝓝 0) := by
  have hle (H : Face D W) (p : ℕ × ℕ) := le_iSup (fun H : Face D W =>
    eLpNorm (fun q => H.gradArray (f p.1) q - H.gradArray (f p.2) q) 2 H.measure +
      eLpNorm (fun q => H.rayValues (f p.1) q - H.rayValues (f p.2) q) 2 H.measure) H
  choose U hU lU using fun H : Face D W => complete_square (fun j => (hs j H).1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
      fun p => le_self_add.trans (hle H p))
  choose V hV lV using fun H : Face D W => complete_square (fun j => (hs j H).2)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
      fun p => le_add_self.trans (hle H p))
  refine ⟨U,V,fun H => ⟨hU H,hV H⟩,fun H i => ?_,?_⟩
  · have hr (s : Set (W.J × Space)) : H.measure.restrict s ≤ H.measure := Measure.restrict_le_self
    have hsq {κ : Type _} [Fintype κ] {x : W.J × Space → EuclideanSpace ℂ κ}
        (hx : MemLp x 2 H.measure) (a : κ) : H.LocalSquare fun q => x q a := fun c d R _ _ =>
      (hx.mono_measure (hr _)).of_le ((EuclideanSpace.proj a :
        EuclideanSpace ℂ κ →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
          (hx.1.mono_measure (hr _))) (.of_forall fun q => PiLp.norm_apply_le _ a)
    have hli {κ : Type _} [Fintype κ] {F : ℕ → W.J × Space → EuclideanSpace ℂ κ}
        {x : W.J × Space → EuclideanSpace ℂ κ}
        (hx : Tendsto (fun j => eLpNorm (fun q => F j q - x q) 2 H.measure) atTop (𝓝 0)) (a : κ) :
        H.LocalLimit (fun j q => F j q a) fun q => x q a := fun c d R _ _ =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => zero_le) fun j =>
        (eLpNorm_mono fun q => PiLp.norm_apply_le (F j q - x q) a).trans
          (eLpNorm_mono_measure _ (hr _))
    exact Face.IsGradient.limit (fun j => H.classical_gradient (hf j i)) (hu H i).square
      (fun k => hsq (hU H) (i,k)) (hsq (hV H) i) ((hu H i).limit _ _ (fun j => hf j i) (l i))
      (fun k => hli (lU H) (i,k)) (hli (lV H) i)
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨⟨m,n⟩,hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hc ε hε)
    filter_upwards [eventually_ge_atTop m] with j hj
    refine iSup_le fun H => ?_
    have hl := tendsto_const_nhds (x := ε) (f := atTop) |>.add ((lU H).add (lV H))
    rw [add_zero,add_zero] at hl
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    refine (add_le_add (error_split (fun j => (hs j H).1) (hU H) j k)
      (error_split (fun j => (hs j H).2) (hV H) j k)).trans ?_
    rw [add_add_add_comm]
    exact add_le_add_left ((hle H (j,k)).trans (hN (j,k) ⟨hj,hk⟩)) _

end Curvature.ProductSlab
