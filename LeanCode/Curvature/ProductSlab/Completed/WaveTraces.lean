import Curvature.ProductSlab.Completed.WaveBounds

/-!
# Trace formulas and classical representatives of the completed waves

Theorem `st:restart:completed-wave:evolution`, the common waves and the traces. For common data and
sources the waves in `C(I;E₀)` and in `C(I;E_*)` coincide, and the weak derivatives of the trace of
φ are `∇_P(tr φ) = (1 - N⊗N) tr(dφ)` and `ℓ(tr φ) = tr W + N·tr(dφ)` with `N = σN_σ`. If the
position equals a smooth function in the sense of distributions in the interior, the weak
derivatives of the traces are the classical ones of this function and of its frame components.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (Gradient HasWeakDeriv)
open Restart.Completed (HomOne Energy Graph ofFunction ofFunction_apply)
open Wave (dx)
open Wave.Normal (strip direction interior_dx)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

section Separation

/-- Locally integrable functions with the same distribution agree almost everywhere. -/
theorem ofFunction_ae {Ω : Opens (ℝ × Space)} {f g : ℝ × Space → ℂ}
    (hf : LocallyIntegrableOn f Ω volume) (hg : LocallyIntegrableOn g Ω volume)
    (h : ofFunction volume Ω f = ofFunction volume Ω g) : f =ᵐ[volume.restrict Ω] g := by
  have hz : (f - g) =ᵐ[volume.restrict Ω] 0 := by
    refine Sobolev.test_separation (hf.sub hg) fun ψ => ?_
    have he := congrArg (fun T : 𝓓'(Ω, ℂ) => T ψ) h
    change ofFunction volume Ω f ψ = ofFunction volume Ω g ψ at he
    rw [ofFunction_apply hf,ofFunction_apply hg] at he
    rw [Sobolev.test_integral_eq]
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (Sobolev.integrable_test_smul hf ψ) (Sobolev.integrable_test_smul hg ψ),he,
      sub_self]
  filter_upwards [hz] with p hp
  exact sub_eq_zero.mp hp

/-- If a curve is represented by a smooth function on interior tests, its joint representatives
agree with this function almost everywhere. -/
theorem smooth_curve {u : ℝ → Space → ℂ} (hu : LocalCurve W.a W.b u) {φ U : ℝ × Space → ℂ}
    (hφ : Joint W.a W.b u φ) (hU : ContDiffOn ℝ ∞ U (openStrip W.a W.b))
    (he : stripDist W.a W.b u = ofFunction volume (openStrip W.a W.b) U) :
    φ =ᵐ[volume.restrict (openStrip W.a W.b)] U := by
  rw [stripDist_eq hφ (hu.locally hφ)] at he
  exact ofFunction_ae ((hu.locally hφ).mono_set openStrip_subset)
    (hU.continuousOn.locallyIntegrableOn (openStrip W.a W.b).isOpen.measurableSet) he

/-- Frame derivatives of a function which is smooth in the open strip. -/
theorem open_frameD {U : ℝ × Space → ℂ} (hU : ContDiffOn ℝ ∞ U (openStrip W.a W.b)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (D.frameD i U) (openStrip W.a W.b) := by
  have h₁ (a : Fin 3) : ContDiffOn ℝ ∞ (dx U a) (openStrip W.a W.b) :=
    ((hU.fderiv_of_isOpen (m := ∞) (openStrip W.a W.b).isOpen (by simp)).clm_apply
      contDiffOn_const).congr fun z hz => interior_dx open_strip hz
        (Face.open_differentiable (hU.of_le (by simp)) hz) a
  exact ContDiffOn.sum fun a _ => ((D.leg_component W i a).mono openStrip_subset).smul (h₁ a)

end Separation

namespace Face

variable {H : Face D W}

/-- Limits of combinations with bounded continuous coefficients. -/
theorem LocalLimit.combination {ι : Type*} [Fintype ι] {F : ι → ℕ → W.J × Space → ℂ}
    {u : ι → W.J × Space → ℂ} {c : ι → W.J × Space → ℝ} {C : ℝ} (hc : ∀ i, Continuous (c i))
    (hb : ∀ i q, ‖c i q‖ ≤ C) (hF : ∀ i j, H.LocalSquare (F i j)) (hu : ∀ i, H.LocalSquare (u i))
    (l : ∀ i, H.LocalLimit (F i) (u i)) :
    H.LocalSquare (fun q => ∑ i, c i q • u i q) ∧
      H.LocalLimit (fun j q => ∑ i, c i q • F i j q) fun q => ∑ i, c i q • u i q := by
  have hm {v : W.J × Space → ℂ} {ν : Measure (W.J × Space)} (hv : MemLp v 2 ν) (i : ι) :
      AEStronglyMeasurable (fun q => c i q • v q) ν := (hc i).aestronglyMeasurable.smul hv.1
  have hn {v : W.J × Space → ℂ} {ν : Measure (W.J × Space)} (i : ι) :
      eLpNorm (fun q => c i q • v q) 2 ν ≤ ENNReal.ofReal C * eLpNorm v 2 ν := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun q => ?_) 2
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb i q) (norm_nonneg _)
  constructor
  · intro s t R hs ht
    refine memLp_finsetSum _ fun i _ => ?_
    have hv := hu i s t R hs ht
    exact ⟨hm hv i,(hn i).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2)⟩
  · intro s t R hs ht
    set ν := H.measure.restrict (part W s t R)
    have h₁ : Tendsto (fun j => ∑ i, ENNReal.ofReal C * eLpNorm (fun q => F i j q - u i q) 2 ν)
        atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
        null_mul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top (l i s t R hs ht)
      simpa only [Finset.sum_const_zero] using h
    refine null_of_le h₁ fun j => ?_
    have he : (fun q => ∑ i, c i q • F i j q - ∑ i, c i q • u i q) =
        ∑ i, fun q => c i q • (F i j q - u i q) := by
      funext q
      rw [Finset.sum_apply q Finset.univ,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
    rw [he]
    exact (eLpNorm_sum_le (fun i _ => hm ((hF i j s t R hs ht).sub (hu i s t R hs ht)) i)
      one_le_two).trans (Finset.sum_le_sum fun i _ => hn i)

theorem normalComp_bound (k : Fin 3) (q : W.J × Space) : ‖H.normalComp k q‖ ≤ 1 := by
  rw [Real.norm_eq_abs,← sq_le_one_iff_abs_le_one,← H.normalComp_unit q]
  exact Finset.single_le_sum (f := fun i => H.normalComp i q ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)

/-- The trace formulas. If smooth functions, their normal derivatives and their frame derivatives
converge in `H¹` on interior cylinders, the trace of the limit has the weak derivatives
`(1 - N⊗N) tr(dφ)` and `tr W + N·tr(dφ)`. -/
theorem trace_gradient (hc : D.Cut W Λ K) {f : ℕ → ℝ × Space → ℂ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (Wave.Normal.strip W.a W.b)) {φ w : ℝ × Space → ℂ}
    {e : Fin 3 → ℝ × Space → ℂ} {P Q : Fin 4 → ℝ × Space → ℂ}
    {R : Fin 3 → Fin 4 → ℝ × Space → ℂ} (l₀ : H1Limit W.a W.b f φ P)
    (l₁ : H1Limit W.a W.b (fun j => hc.normal.vel (f j)) w Q)
    (l₂ : ∀ i, H1Limit W.a W.b (fun j => D.frameD i (f j)) (e i) (R i))
    {u ζ : W.J × Space → ℂ} {τ : Fin 3 → W.J × Space → ℂ} (hu : H.IsTrace φ u)
    (hζ : H.IsTrace w ζ) (hτ : ∀ i, H.IsTrace (e i) (τ i)) :
    H.IsGradient u (fun k q => τ k q - H.normalComp k q • ∑ i, H.normalComp i q • τ i q)
      fun q => ζ q + ∑ i, H.normalComp i q • τ i q := by
  have hfo (j) : ContDiffOn ℝ ∞ (f j) (openStrip W.a W.b) := (hf j).mono openStrip_subset
  have hv (j) : ContDiffOn ℝ ∞ (hc.normal.vel (f j)) (openStrip W.a W.b) :=
    (hc.vel_smooth (hf j)).mono openStrip_subset
  have hd (i j) : ContDiffOn ℝ ∞ (D.frameD i (f j)) (openStrip W.a W.b) :=
    (Framed.frameD_smooth (hf j) i).mono openStrip_subset
  have L₁ := hζ.limit _ Q hv l₁
  have L₂ (i) := (hτ i).limit _ (R i) (hd i) (l₂ i)
  have hk (x : Fin 3 → ℂ) (k : Fin 3) (q : W.J × Space) :
      ∑ i, ((if k = i then (1:ℝ) else 0) - H.normalComp k q * H.normalComp i q) • x i =
        x k - H.normalComp k q • ∑ i, H.normalComp i q • x i := by
    simp only [sub_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,mul_smul,Finset.smul_sum]
  have h₁ (k : Fin 3) := LocalLimit.combination (H := H) (C := 2)
    (c := fun i q => (if k = i then (1:ℝ) else 0) - H.normalComp k q * H.normalComp i q)
    (fun i => continuous_const.sub ((H.normalComp_continuous k).mul (H.normalComp_continuous i)))
    (fun i q => by
      have h := mul_le_mul (normalComp_bound (H := H) k q) (normalComp_bound (H := H) i q)
        (norm_nonneg _) zero_le_one
      rw [← norm_mul] at h
      refine (norm_sub_le _ _).trans ?_
      have h₀ : ‖(if k = i then (1:ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      linarith) (fun i j => open_incl (hd i j)) (fun i => (hτ i).square) L₂
  simp only [hk] at h₁
  have h₂ := LocalLimit.combination (H := H) (ι := Option (Fin 3)) (C := 1)
    (F := fun i j q => i.elim (hc.normal.vel (f j) (incl q)) fun i => D.frameD i (f j) (incl q))
    (u := fun i q => i.elim (ζ q) fun i => τ i q)
    (c := fun i q => i.elim 1 fun i => H.normalComp i q)
    (fun i => by cases i with
      | none => exact continuous_const
      | some i => exact H.normalComp_continuous i)
    (fun i q => by cases i with
      | none => exact norm_one.le
      | some i => exact normalComp_bound i q)
    (fun i j => by cases i with
      | none => exact open_incl (hv j)
      | some i => exact open_incl (hd i j))
    (fun i => by cases i with
      | none => exact hζ.square
      | some i => exact (hτ i).square)
    (fun i => by cases i with
      | none => exact L₁
      | some i => exact L₂ i)
  simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,one_smul] at h₂
  exact IsGradient.limit (fun j => H.classical_gradient (hfo j)) hu.square (fun k => (h₁ k).1) h₂.1
    (hu.limit f P hfo l₀) (fun k => (h₁ k).2) h₂.2

end Face

section Waves

variable (hc : CommonChart D W Λ K ε M η)

/-- The common waves. Data and sources which agree in the two classes give the same wave. -/
theorem CommonChart.common_wave {F₀ : SumForcing W.a W.b} {F : HomForcing W.a W.b}
    (hF : ∀ᵐ t ∂stripTime W.a W.b, (F₀ t : Space → ℂ) =ᵐ[volume] (F t).value)
    {y : C(Icc W.a W.b, Energy)} {v : C(Icc W.a W.b, Graph (chartWeight η))}
    (e₀ : WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
      fun t => F₀ t)
    (e : WaveEquation hc.cut.normal (graphPosition W.lt.le v) (graphVelocity W.lt.le v)
      fun t => (F t).value) {s : W.J} (hs : (y s).fst = Graph.position (v s))
    (hs' : ((y s).snd : Space → ℂ) =ᵐ[volume] (Graph.velocity (v s)).value) :
    (∀ t : W.J, (y t).fst = Graph.position (v t) ∧
      ((y t).snd : Space → ℂ) =ᵐ[volume] (Graph.velocity (v t)).value) ∧
    energyPosition W.lt.le y = graphPosition W.lt.le v := by
  obtain ⟨f,hf⟩ := (sum_source F₀).joint
  have he : stripDist W.a W.b (fun t => (F₀ t : Space → ℂ)) =
      stripDist W.a W.b fun t => ((F t).value : Space → ℂ) :=
    stripDist_congr hf ((sum_source F₀).locally hf) hF
  have e' : WaveEquation hc.cut.normal (graphPosition W.lt.le v) (graphVelocity W.lt.le v)
      fun t => (F₀ t : Space → ℂ) := ⟨e.time,e.box.trans he.symm⟩
  have h := energy_graph_unique (N := hc.cut.normal) (s := s) e₀ e' (by rw [hs]) hs'
  exact ⟨h,funext fun t => by rw [energyPosition,graphPosition,(h _).1]⟩

variable {F : HomForcing W.a W.b} {v : C(Icc W.a W.b, Graph (chartWeight η))}
  (e : WaveEquation hc.cut.normal (graphPosition W.lt.le v) (graphVelocity W.lt.le v)
    fun t => (F t).value)
  {φ w : ℝ × Space → ℂ} {g m : Fin 3 → ℝ × Space → ℂ} {G : Fin 3 → Fin 3 → ℝ × Space → ℂ}
  (r : GraphFields W.lt.le v φ w g m G)
include e r

/-- `st:restart:completed-wave:evolution` (2), the trace formulas for a wave in `C(I;E_*)`. The
functions φ, W and `e_iφ` have local traces, and the weak derivatives of the trace of φ are
`∇_P(tr φ) = (1 - N⊗N) tr(dφ)` and `ℓ(tr φ) = tr W + N·tr(dφ)` with `N = σN_σ`. -/
theorem CommonChart.trace_formulas (H : Face D W) :
    (∃ (u ζ : W.J × Space → ℂ) (τ : Fin 3 → W.J × Space → ℂ), H.IsTrace φ u ∧ H.IsTrace w ζ ∧
      ∀ i, H.IsTrace (fun z => ∑ a, D.legAt i z a • g a z) (τ i)) ∧
    ∀ (u ζ : W.J × Space → ℂ) (τ : Fin 3 → W.J × Space → ℂ), H.IsTrace φ u → H.IsTrace w ζ →
      (∀ i, H.IsTrace (fun z => ∑ a, D.legAt i z a • g a z) (τ i)) →
      ∀ U V, H.WeakPair (fun _ : Unit => φ) U V →
        (∀ k, (fun q => U q ((),k)) =ᵐ[H.measure] fun q => τ k q -
          H.normalComp k q • ∑ i, H.normalComp i q • τ i q) ∧
        (fun q => V q ()) =ᵐ[H.measure] fun q => ζ q + ∑ i, H.normalComp i q • τ i q := by
  obtain ⟨f,h,k,-⟩ := hc.graph_approximation e
  obtain ⟨F',hF⟩ := joint_value (Lp.aestronglyMeasurable F)
  obtain ⟨-,l₀,l₂,l₁,-⟩ := k.fields φ w F' g m G r hF
  choose R l₂ using l₂
  have hf (j) : ContDiffOn ℝ ∞ (f j) (strip W.a W.b) := (h j).smooth
  constructor
  · obtain ⟨u,hu⟩ := H.exists_trace (fun j => (hf j).mono openStrip_subset) l₀
    obtain ⟨ζ,hζ⟩ := H.exists_trace
      (fun j => (hc.cut.vel_smooth (hf j)).mono openStrip_subset) l₁
    choose τ hτ using fun i => H.exists_trace
      (fun j => (Framed.frameD_smooth (D := D.toFramed) (hf j) i).mono openStrip_subset) (l₂ i)
    exact ⟨u,ζ,τ,hu,hζ,hτ⟩
  · intro u ζ τ hu hζ hτ U V p
    obtain ⟨u',hu',gu⟩ := p.weak ()
    have h₁ := Face.trace_gradient hc.cut hf l₀ l₁ l₂ hu hζ hτ
    exact (gu.congr (hu'.unique hu) (fun _ => .rfl) .rfl).unique h₁

/-- If the position equals a smooth function on interior tests, the curves `e_iφ` are represented by
the classical frame derivatives of this function. -/
theorem CommonChart.frame_representative {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ U (openStrip W.a W.b)) (he : stripDist W.a W.b (graphPosition W.lt.le v) =
      ofFunction volume (openStrip W.a W.b) U) (i : Fin 3) :
    (fun z => ∑ a, D.legAt i z a • g a z) =ᵐ[volume.restrict (openStrip W.a W.b)]
      D.frameD i U := by
  obtain ⟨f,h,k,-⟩ := hc.graph_approximation e
  obtain ⟨F',hF⟩ := joint_value (Lp.aestronglyMeasurable F)
  have l₀ := (k.fields φ w F' g m G r hF).2.1
  have hφ := smooth_curve (graphPosition_curve W.lt.le v) r.position hU he
  have h₁ (a : Fin 3) : g a =ᵐ[volume.restrict (openStrip W.a W.b)]
      fun z => fderiv ℝ U z (direction (d := 3) a.succ) :=
    HasWeakDeriv.unique ((l₀.weak a.succ).congr hφ .rfl)
      (Sobolev.hasWeakDeriv_of_contDiffOn (hU.of_le (by simp)) _)
  filter_upwards [ae_all_iff.mpr h₁,
    ae_restrict_mem (openStrip W.a W.b).isOpen.measurableSet] with z hz hm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hz a]
  exact congrArg (D.legAt i z a • ·) (interior_dx open_strip hm
    (Face.open_differentiable (hU.of_le (by simp)) hm) a).symm

/-- The face derivatives in (1) are the classical ones of the three functions `e_iU` if the position
equals the smooth function U on interior tests. -/
theorem CommonChart.graph_classical {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ U (openStrip W.a W.b)) (he : stripDist W.a W.b (graphPosition W.lt.le v) =
      ofFunction volume (openStrip W.a W.b) U) {H : Face D W}
    {X : W.J × Space → EuclideanSpace ℂ (Fin 3 × Fin 3)}
    {Y : W.J × Space → EuclideanSpace ℂ (Fin 3)}
    (p : H.WeakPair (fun i z => ∑ a, D.legAt i z a • g a z) X Y) :
    X =ᵐ[H.measure] H.gradArray (fun i => D.frameD i U) ∧
      Y =ᵐ[H.measure] H.rayValues fun i => D.frameD i U :=
  p.classical (open_frameD hU) (hc.frame_representative e r hU he)

end Waves

/-- The face derivatives in (2) are the classical ones of U if the position equals the smooth
function U on interior tests. -/
theorem energy_classical {y : C(Icc W.a W.b, Energy)} {φ : ℝ × Space → ℂ}
    (hφ : Joint W.a W.b (energyPosition W.lt.le y) φ) {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ U (openStrip W.a W.b)) (he : stripDist W.a W.b (energyPosition W.lt.le y) =
      ofFunction volume (openStrip W.a W.b) U) {H : Face D W}
    {X : W.J × Space → EuclideanSpace ℂ (Unit × Fin 3)} {Y : W.J × Space → EuclideanSpace ℂ Unit}
    (p : H.WeakPair (fun _ : Unit => φ) X Y) :
    X =ᵐ[H.measure] H.gradArray (fun _ : Unit => U) ∧
      Y =ᵐ[H.measure] H.rayValues fun _ : Unit => U :=
  p.classical (fun _ => hU) fun _ => smooth_curve (energyPosition_curve W.lt.le y) hφ hU he

end Curvature.ProductSlab
