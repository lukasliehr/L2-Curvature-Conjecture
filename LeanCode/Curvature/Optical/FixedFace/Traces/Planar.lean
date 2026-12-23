import Curvature.Sharp.Sobolev.Real
import Curvature.Sharp.Euclidean.Energy.Space
import Curvature.Optical.ParallelFrame.RaySup

/-!
# Planar embeddings for magnitudes on the sections of a slab

For `st:a19-ordinary-incoming:traces` and `st:fd109-3:lapse-traces`. A `C¹`
function on the plane with square integrable values and gradient is a real
`H¹` function. Apply the planar embedding of order one to the smooth
regularizations `√(f² + δ²) - δ` of a magnitude on one section and pass to
the limit by Fatou's lemma. Integration in time gives the mixed norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X time slab tx SlabGraph.graph SlabGraph.inverse SlabGraph.physical_inverse)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient classicalGradient embedL2
  embedGradientL2 Complexified)
open RaySup (Field strip Control)
open DivCurl.Recovery

section Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : X → V}

omit [FiniteDimensional ℝ V] in
theorem gradient_norm (f : X → V) (x : X) :
    ‖classicalGradient f x‖ ≤ √2 * ‖fderiv ℝ f x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,mul_pow,Real.sq_sqrt (by norm_num),Fin.sum_univ_two]
  have hh (i : Fin 2) : ‖fderiv ℝ f x (axis i)‖ ≤ ‖fderiv ℝ f x‖ := by
    simpa only [Sobolev.norm_axis,mul_one] using (fderiv ℝ f x).le_opNorm (axis i)
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (hh 0) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hh 1) 2
  exact (add_le_add h₀ h₁).trans_eq (two_mul _).symm

theorem classical_weak (hf : ContDiff ℝ 1 f) : HasWeakGradient ⊤ f (classicalGradient f) :=
  ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    fun i => Sobolev.hasWeakDeriv_of_contDiffOn hf.contDiffOn (axis i)⟩

/-- A `C¹` function with square integrable values and gradient lies in `H¹`. -/
theorem classical_space (hf : ContDiff ℝ 1 f) (h₂ : MemLp f 2 volume)
    (hd : MemLp (classicalGradient f) 2 volume) :
    ∃ u : Hs.realSpace 1 2 V, Hs.realPhysical zero_le_one u = h₂.toLp f ∧
      ‖u‖ ^ 2 = ‖h₂.toLp f‖ ^ 2 + ‖hd.toLp _‖ ^ 2 := by
  letI : CompleteSpace (Complexified V) := FiniteDimensional.complete ℂ _
  have hw : HasWeakGradient ⊤ (h₂.toLp f) (hd.toLp _) := by
    have h := classical_weak hf
    exact ⟨h.1.congr (ae_restrict_of_ae h₂.coeFn_toLp.symm),fun i =>
      (h.2 i).congr (ae_restrict_of_ae h₂.coeFn_toLp.symm) (ae_restrict_of_ae
        (hd.coeFn_toLp.symm.mono fun _ he => congrArg (fun y : Gradient 2 V => y i) he))⟩
  let Y : SlabGraph.graph (Complexified V) :=
    ⟨(embedL2 (h₂.toLp f),embedGradientL2 (hd.toLp _)),hw.embed⟩
  have he : Hs.physical zero_le_one (SlabGraph.inverse Y) = embedL2 (h₂.toLp f) :=
    SlabGraph.physical_inverse Y
  let u : Hs.realSpace 1 2 V :=
    ⟨SlabGraph.inverse Y,Sharp.RealEnergy.real_of_physical zero_le_one he⟩
  have hu : Hs.realPhysical zero_le_one u = h₂.toLp f :=
    Sobolev.embedL2_injective ((Hs.embedL2_realPhysical _ u).trans he)
  have h := Hs.real_norm_one_sq (u := u) (G := hd.toLp _) (by rw [hu]; exact hw)
  exact ⟨u,hu,by rw [h,hu]⟩

/-- The planar embedding of order one, in the extended reals. -/
theorem classical_bound (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 2 ≤ r) :
    eLpNorm f (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (4*√r) *
      (eLpNorm f 2 volume + eLpNorm (classicalGradient f) 2 volume) := by
  have hp : 0 < 4*√r := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  by_cases h : eLpNorm f 2 volume + eLpNorm (classicalGradient f) 2 volume = ⊤
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  rw [ENNReal.add_eq_top,not_or] at h
  have h₂ : MemLp f 2 volume :=
    ⟨hf.continuous.aestronglyMeasurable,lt_top_iff_ne_top.mpr h.1⟩
  have hd : MemLp (classicalGradient f) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous hf).aestronglyMeasurable,lt_top_iff_ne_top.mpr h.2⟩
  obtain ⟨u,hu,hn⟩ := classical_space hf h₂ hd
  have hs := Sharp.PlaneSobolev.real_order_one hr u
  rw [hu,eLpNorm_congr_ae h₂.coeFn_toLp] at hs
  refine hs.trans (mul_le_mul_right ?_ _)
  have hl : ‖u‖ ≤ ‖h₂.toLp f‖ + ‖hd.toLp _‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hn]
    nlinarith [mul_nonneg (norm_nonneg (h₂.toLp f)) (norm_nonneg (hd.toLp _))]
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hl).trans_eq ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm,
    Lp.enorm_toLp,Lp.enorm_toLp]

end Plane

theorem sections_measurable {E : Type*} [NormedAddCommGroup E] {s : ℝ} {u : ℝ × X → E}
    (hu : AEStronglyMeasurable u (slab s)) (p : ℝ≥0∞) :
    AEMeasurable (fun t => eLpNorm (fun x => u (t,x)) p volume) (time s) :=
  ⟨_,Sharp.measurable_tx hu.stronglyMeasurable_mk p,
    (Measure.ae_ae_eq_curry_of_prod hu.ae_eq_mk).mono fun _ h => eLpNorm_congr_ae h⟩

variable {s A : ℝ} {f g a : Field}

/-- The embedding on one section, for a magnitude with a smooth square. -/
theorem slice_bound (d : Control s A f g a) {t : ℝ} (ht : t ∈ Icc 0 s) {r : ℝ} (hr : 2 ≤ r) :
    eLpNorm (fun x => f (t,x)) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (4*√r) *
      (eLpNorm (fun x => f (t,x)) 2 volume +
        ENNReal.ofReal (√2*√A) * eLpNorm (fun x => a (t,x)) 2 volume) := by
  let u (n : ℕ) (x : X) := Kato.regularize f (1/(n+1:ℝ)) (t,x)
  have hp (n : ℕ) : 0 < 1/(n+1:ℝ) := by positivity
  have hs (n : ℕ) : ContDiff ℝ 1 (u n) := RaySup.slice_smooth (d.regular (hp n)) ht
  have hz (x : X) : (t,x) ∈ strip s := ⟨ht,mem_univ _⟩
  have hl : eLpNorm (fun x => f (t,x)) (ENNReal.ofReal r) volume ≤
      liminf (fun n => eLpNorm (u n) (ENNReal.ofReal r) volume) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hs n).continuous.aestronglyMeasurable) _
      (.of_forall fun x => Kato.limit (d.length _ (hz x)))
  refine hl.trans ((liminf_le_liminf (.of_forall fun n => ?_)).trans_eq (liminf_const _))
  refine (classical_bound (hs n) hr).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
  · refine eLpNorm_mono fun x => ?_
    have h := Kato.range (hp n) (d.length _ (hz x))
    rw [Real.norm_of_nonneg (show 0 ≤ u n x from h.1),Real.norm_of_nonneg (d.length _ (hz x))]
    exact h.2
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    refine (gradient_norm (u n) x).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((d.regular_spatial (hp n) ht x).trans ?_)
      (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)

/-- First the plane norm of exponent `r`, then the square integral in time. -/
theorem mixed_bound (d : Control s A f g a) {r : ℝ} (hr : 2 ≤ r) :
    tx s 2 (ENNReal.ofReal r) f ≤ ENNReal.ofReal (4*√r) *
      (eLpNorm f 2 (slab s) + ENNReal.ofReal (√2*√A) * eLpNorm a 2 (slab s)) := by
  have hf := RaySup.measurable d.continuous
  have ha := RaySup.measurable d.space
  let b (t : ℝ) := eLpNorm (fun x => f (t,x)) 2 volume
  let c (t : ℝ) := eLpNorm (fun x => a (t,x)) 2 volume
  have hb : eLpNorm b 2 (time s) = eLpNorm f 2 (slab s) := Sharp.tx_two hf
  have hc : eLpNorm c 2 (time s) = eLpNorm a 2 (slab s) := Sharp.tx_two ha
  have mb := sections_measurable hf 2
  have mc := sections_measurable ha 2
  let k := ENNReal.ofReal (√2*√A)
  have md : AEMeasurable (fun t => k * c t) (time s) := mc.const_mul k
  have hh : tx s 2 (ENNReal.ofReal r) f ≤ ENNReal.ofReal (4*√r) *
      eLpNorm (b + fun t => k * c t) 2 (time s) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (mb.add md).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [enorm_eq_self,enorm_eq_self]
    exact slice_bound d ht hr
  refine hh.trans (mul_le_mul_right ?_ _)
  rw [← hb,← hc]
  refine (eLpNorm_add_le mb.aestronglyMeasurable md.aestronglyMeasurable one_le_two).trans
    (add_le_add le_rfl ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 mc.aestronglyMeasurable (.of_forall fun t => ?_)
  rw [enorm_eq_self,enorm_eq_self]

end Curvature.Optical.FixedFace.Traces
