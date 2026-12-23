import Curvature.ProductSlab.Completed.PathFields
import Curvature.ProductSlab.Completed.PathSizes
import Curvature.ProductSlab.Completed.VolumeLimit

/-!
# Limits of the acceleration and of the commutators

Step 3 of `st:fd160-1:path-limit`. The arrays `aT²φ_j` and `[□,e_p]φ_j` are Cauchy in `L²(dV)`. The
first limit is `a(-F + Δφ + a·dφ)` by the splitting of the wave operator and convergence on the
cylinders. The second one is `□(e_pφ) - e_pF` in distributions, since `e_pφ_j`, their images under
the wave operator and `e_pF_j` converge on the cylinders.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Distributions Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Framed (frameD_smooth frameD_sub frameD_congr vel_contDiff strip_timeD_congr)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (Gradient)
open Restart.Completed (HomOne Graph ofFunction ofFunction_apply)
open Wave (dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Distributions

variable {a b Λ : ℝ} {f : ℕ → ℝ × Space → ℂ} {u v : ℝ × Space → ℂ}

/-- Limits on the cylinders are limits of distributions on the open strip. -/
theorem CylinderLimit.distribution (h : CylinderLimit a b f u)
    (hf : ∀ j, ContinuousOn (f j) (strip a b)) (ψ : 𝓓(openStrip a b, ℝ)) :
    Tendsto (fun j => ofFunction volume (openStrip a b) (f j) ψ) atTop
      (𝓝 (ofFunction volume (openStrip a b) u ψ)) := by
  rw [ofFunction_apply ((h.locally hf).mono_set openStrip_subset)]
  refine (h.pairing hf ψ.contDiff.continuous ψ.hasCompactSupport ψ.tsupport_subset).congr
    fun j => ?_
  exact (ofFunction_apply (((hf j).mono openStrip_subset).locallyIntegrableOn
    (openStrip a b).isOpen.measurableSet) ψ).symm

/-- The wave operator passes to limits on the cylinders. -/
theorem CylinderLimit.box (N : NormalMetric a b Λ) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (strip a b))
    (h : CylinderLimit a b f u) (hw : ∀ j, ContinuousOn (N.wave (f j)) (strip a b))
    (h' : CylinderLimit a b (fun j => N.wave (f j)) v) :
    N.box strip_sub (ofFunction volume (openStrip a b) u) =
      ofFunction volume (openStrip a b) v := by
  ext ψ
  rw [NormalMetric.box_apply]
  refine tendsto_nhds_unique (h.distribution (fun j => (hf j).continuousOn) _)
    ((h'.distribution hw ψ).congr fun j => ?_)
  rw [← NormalMetric.box_ofFunction N strip_sub ((hf j).mono openStrip_subset),
    NormalMetric.box_apply]

end Distributions

section Sources

variable {a b : ℝ}

/-- The spatial derivatives of a smooth representative of a source with values in `Ḣ¹`. -/
theorem hom_slice_gradient {f : ℝ × Space → ℂ} (h : StripField a b f) {F : ℝ → HomOne}
    (hF : ∀ᵐ t ∂stripTime a b, (fun x => f (t,x)) =ᵐ[volume] (F t).value) (i : Fin 3) :
    ∀ᵐ t ∂stripTime a b, (fun x => dx f i (t,x)) =ᵐ[volume] fun x => (F t).gradient x i := by
  filter_upwards [hF,ae_restrict_mem measurableSet_Icc] with t ht hm
  have he : F t = h.position ⟨t,hm⟩ :=
    Subtype.ext (Lp.ext (ht.symm.trans (h.position_value ⟨t,hm⟩).symm) : (F t).value = _)
  rw [he]
  exact (h.position_gradient ⟨t,hm⟩ i).symm

/-- Convergence of sources in `L²(I;Ḣ¹)` gives convergence of the spatial derivatives. -/
theorem gradient_cylinder {f : ℕ → ℝ × Space → ℂ} (h : ∀ j, StripField a b (f j))
    {F : ℕ → HomForcing a b} {F₀ : HomForcing a b} (l : Tendsto F atTop (𝓝 F₀))
    (hF : ∀ j, ∀ᵐ t ∂stripTime a b, (fun x => f j (t,x)) =ᵐ[volume] (F j t).value)
    {P : ℝ × Space → Gradient 3 ℂ} (hP : Joint a b (fun t => (F₀ t).gradient) P) (i : Fin 3) :
    CylinderLimit a b (fun j => dx (f j) i) fun z => P z i := by
  have hs : MeasurableSet (strip a b) := measurableSet_Icc.prod MeasurableSet.univ
  have hj (j : ℕ) := ((h j).dx i).smooth.continuousOn.aestronglyMeasurable (μ := volume) hs
  have hm : AEStronglyMeasurable (fun z => P z i) (volume.restrict (strip a b)) :=
    (measurable_pi_iff.mp ((PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℂ).measurable.comp
      hP.measurable) i).aestronglyMeasurable
  refine ⟨hj,hm,fun r => ?_⟩
  have h₁ := ENNReal.Tendsto.const_mul (a := ‖gradientLocal i r‖ₑ)
    (tendsto_iff_enorm_sub_tendsto_zero.mp l) (.inr enorm_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  rw [Lp.enorm_def]
  refine cylinder_slices ((hj j).sub hm) enorm_ne_top ?_
  filter_upwards [hP.slices,hom_slice_gradient (h j) (hF j) i,Lp.coeFn_sub (F j) F₀]
    with t h₁ h₂ h₃
  have he : (fun x => (dx (f j) i - fun z => P z i) (t,x)) =ᵐ[volume.restrict (ball 0 r)]
      gradientLocal i r ((F j - F₀) t) := by
    rw [h₃,Pi.sub_apply,map_sub]
    refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
    filter_upwards [ae_restrict_of_ae h₁,ae_restrict_of_ae h₂,gradientLocal_ae i r (F j t),
      gradientLocal_ae i r (F₀ t)] with x e₁ e₂ e₃ e₄
    rw [Pi.sub_apply,Pi.sub_apply,e₁,e₂,← e₃,← e₄]
  rw [eLpNorm_congr_ae he,← Lp.enorm_def]
  exact (gradientLocal i r).le_opENorm _

end Sources

section Operators

variable {S : ℝ} (D : Framed S) {W : Window S} {lam K : ℝ} (N : NormalMetric W.a W.b lam)

/-- The commutator `[□,e_p]f` of a function on the strip. -/
def Framed.commAt (p : Fin 3) (f : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  N.wave (D.frameD p f) z - D.frameD p (N.wave f) z

/-- The component `a_pT²f` of a function on the strip. -/
def Framed.accelAt (p : Fin 3) (f : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  D.accAt p z • N.vel (N.vel f) z

variable {D} {f g : ℝ × Space → ℂ}

theorem StripField.commAt (h : StripField W.a W.b f) (p : Fin 3) :
    StripField W.a W.b (D.commAt N p f) :=
  ((h.frameD D p).wave N).sub ((h.wave N).frameD D p)

theorem StripField.accelAt (hc : D.Cut W lam K) (h : StripField W.a W.b f) (p : Fin 3) :
    StripField W.a W.b (D.accelAt N p f) :=
  ((h.vel N).vel N).smul (D.accAt_smooth hc p)

theorem commAt_sub (h : StripField W.a W.b f) (h' : StripField W.a W.b g) (p : Fin 3) :
    EqOn (D.commAt N p fun z => f z - g z) (fun z => D.commAt N p f z - D.commAt N p g z)
      (strip W.a W.b) := by
  intro z hz
  have h₁ : N.wave (D.frameD p fun z => f z - g z) z =
      N.wave (D.frameD p f) z - N.wave (D.frameD p g) z :=
    (N.wave_congr isOpen_univ (fun q hq => frameD_sub h.smooth h'.smooth p hq.1)
      ⟨hz,mem_univ z⟩).trans (StripField.wave_sub N (h.frameD D p) (h'.frameD D p) hz)
  have h₂ : D.frameD p (N.wave fun z => f z - g z) z =
      D.frameD p (N.wave f) z - D.frameD p (N.wave g) z :=
    (frameD_congr (StripField.wave_sub N h h') p hz).trans
      (frameD_sub (h.wave N).smooth (h'.wave N).smooth p hz)
  change N.wave (D.frameD p fun z => f z - g z) z - D.frameD p (N.wave fun z => f z - g z) z = _
  rw [h₁,h₂]
  exact sub_sub_sub_comm _ _ _ _

theorem accelAt_sub (h : StripField W.a W.b f) (h' : StripField W.a W.b g) (p : Fin 3) :
    EqOn (D.accelAt N p fun z => f z - g z) (fun z => D.accelAt N p f z - D.accelAt N p g z)
      (strip W.a W.b) := by
  intro z hz
  have h₁ : N.vel (N.vel fun z => f z - g z) z = N.vel (N.vel f) z - N.vel (N.vel g) z :=
    (congrArg ((N.n z)⁻¹ • ·) (strip_timeD_congr (StripField.vel_sub N h h') hz)).trans
      (StripField.vel_sub N (h.vel N) (h'.vel N) hz)
  change D.accAt p z • N.vel (N.vel fun z => f z - g z) z = _
  rw [h₁,smul_sub]
  rfl

end Operators

section Limits

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)
  {f : ℕ → ℝ × Space → ℂ} (h : ∀ j, StripField W.a W.b (f j))

include hc h

omit hc in
theorem comm_le (hc : D.Cut W Λ K) (p : Fin 3) (q : ℕ × ℕ) :
    (D.total W 2 fun z : W.J × Space => D.commAt hc.normal p (f q.1) (incl z) -
      D.commAt hc.normal p (f q.2) (incl z)) ≤ D.commTotal W (waveDifference W f q) := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun i => D.total W 2 (herm (commLen (D.setting W) i) (waveDifference W f q)))
      (fun _ _ => zero_le) (Finset.mem_univ p))
  refine eLpNorm_congr_norm_ae (.of_forall fun z => ?_)
  have h₁ := hc.herm_comm ((h q.1).sub (h q.2)).smooth p z
  refine (congrArg norm (commAt_sub hc.normal (h q.1) (h q.2) p (incl_strip z)).symm).trans ?_
  rw [waveDifference,h₁,norm_norm]
  rfl

omit hc in
theorem accel_le (hc : D.Cut W Λ K) (p : Fin 3) (q : ℕ × ℕ) :
    (D.total W 2 fun z : W.J × Space => D.accelAt hc.normal p (f q.1) (incl z) -
      D.accelAt hc.normal p (f q.2) (incl z)) ≤ D.accTotal W (waveDifference W f q) := by
  refine eLpNorm_mono_ae (.of_forall fun z => ?_)
  have h₁ := hc.herm_acc ((h q.1).sub (h q.2)).smooth z
  refine (congrArg norm (accelAt_sub hc.normal (h q.1) (h q.2) p (incl_strip z)).symm).le.trans ?_
  rw [waveDifference,h₁,norm_mul,norm_norm,Framed.accelAt,norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [D.lapseLen_incl W z,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun p => D.accAt p (incl z) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p))

variable (s : W.J) {F : ℕ → HomForcing W.a W.b} {F₀ : HomForcing W.a W.b} (hF : ∀ j,
    ∀ᵐ t ∂stripTime W.a W.b, (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] (F j t).value)
    (l : Tendsto F atTop (𝓝 F₀)) {z : Graph (chartWeight η)}
    (hz : Tendsto (fun j => (h j).graphPath hc.cut.normal (chartWeight η) s) atTop (𝓝 z))
include hF l hz

/-- The arrays `aT²φ_j` converge in `L²(dV)` to `a(-F + Δφ + a·dφ)`. -/
theorem CommonChart.acceleration_limit {φ w F' : ℝ × Space → ℂ} {g k : Fin 3 → ℝ × Space → ℂ}
    {H : Fin 3 → Fin 3 → ℝ × Space → ℂ} (e : SecondLimits hc.cut.normal f φ w F' g k H)
    (p : Fin 3) :
    MemLp (fun q : W.J × Space =>
      D.accAt p (incl q) • limitTime D.toFramed F' g H (incl q)) 2 (D.vol W) ∧
    Tendsto (fun j => D.total W 2 fun q : W.J × Space => D.accelAt hc.cut.normal p (f j) (incl q) -
      D.accAt p (incl q) • limitTime D.toFramed F' g H (incl q)) atTop (𝓝 0) :=
  hc.cut.total_of_cylinder (G := fun j => D.accelAt hc.cut.normal p (f j))
    (g := fun q => D.accAt p q • limitTime D.toFramed F' g H q)
    (fun j => hc.cut.field_memLp ((h j).accelAt hc.cut.normal hc.cut p))
    ((e.time hc.cut).smul (D.accAt_smooth hc.cut p).continuousOn)
    (null_of_le (hc.acceleration_cauchy h s hF l hz) (accel_le h hc.cut p))

/-- The arrays `[□,e_p]φ_j` converge in `L²(dV)`, and the limit is `□(e_pφ) - e_pF` in the sense of
distributions on the open strip. -/
theorem CommonChart.commutator_limit {φ w F' : ℝ × Space → ℂ} {g k : Fin 3 → ℝ × Space → ℂ}
    {H : Fin 3 → Fin 3 → ℝ × Space → ℂ} (e : SecondLimits hc.cut.normal f φ w F' g k H)
    {P : ℝ × Space → Gradient 3 ℂ} (hP : Joint W.a W.b (fun t => (F₀ t).gradient) P)
    (p : Fin 3) : ∃ C : ℝ × Space → ℂ, Measurable C ∧
      MemLp (fun q : W.J × Space => C (incl q)) 2 (D.vol W) ∧
      Tendsto (fun j => D.total W 2 fun q : W.J × Space => D.commAt hc.cut.normal p (f j) (incl q) -
        C (incl q)) atTop (𝓝 0) ∧
      hc.cut.normal.box strip_sub (ofFunction volume (openStrip W.a W.b)
          fun z => ∑ a, D.legAt p z a • g a z) =
        ofFunction volume (openStrip W.a W.b) fun z => C z + ∑ a, D.legAt p z a • P z a := by
  obtain ⟨C,hC,h₁,h₂,h₃⟩ := hc.cut.total_limit (fun j => (h j).commAt hc.cut.normal p)
    (null_of_le (hc.commutator_cauchy h s hF l hz) (comm_le h hc.cut p))
  refine ⟨C,hC,h₁,h₂,CylinderLimit.box hc.cut.normal
    (fun j => ((h j).frameD D.toFramed p).smooth)
    (CylinderLimit.sum _ fun a _ => (e.gradient a).smul (D.leg_component W p a).continuousOn)
    (fun j => (((h j).frameD D.toFramed p).wave hc.cut.normal).smooth.continuousOn) ?_⟩
  refine (h₃.add (CylinderLimit.sum Finset.univ fun a _ =>
    (gradient_cylinder (fun j => (h j).wave hc.cut.normal) l hF hP a).smul
      (D.leg_component W p a).continuousOn)).congr (fun j q hq => ?_) EventuallyEq.rfl
  exact sub_add_cancel _ _

end Limits
end Curvature.ProductSlab
