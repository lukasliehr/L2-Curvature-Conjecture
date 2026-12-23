import Curvature.Aggregation.PrefixHeat.ScalarRays

/-!
# The estimates of the compact scalar

The three displays of Lemma `st:fd147-3:cut-heat` for `f_r = χ₀τ(b-1)^r`, `e_r = ηκ^r` on the faces
of a signed prefix. They follow from its face input with the constant `K_f` and from ordinary data
with the constant `K₀`: the hypotheses of `st:p1-source:derivative` at every angle, `d_Pν₀` in
`L²(dt dA_t)` and `χ(0)` in `L⁴(dA₀)`. The constant depends on `K_f`, `K₀` and the radius of the
cutoff. It does not depend on `r`, on the prefix, its chart constant or its caps.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Dispersive.Rays (joint_d joint_nu)
open FIO.Face
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab function_contDiff ordinaryLength)
open Optical.MassiveShear (gradP_screen)
open Slab (side)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-! ### The statement -/

/-- The derivative `Lf_r = L_θ f_r` of the compact scalar along the null direction of its angle. -/
def SignedPrefix.symbolRate {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η) (r : ℕ)
    (q : ℝ × Space) (θ : Sphere) : ℝ := diff X.time (fun q => X.f r q θ) q (X.L q θ)

/-- The displays of `st:fd147-3:cut-heat` with the constant `a`, for every power, every angle and
every real level. The faces have the measure `dt dA_t` and the norm `𝖲 = L²_y L^∞_t` is the one of
the transported chart. The gradients of `Lf_r` and of `τ` are full spatial gradients. -/
structure SignedPrefix.CutEstimates {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    (a : ℝ) : Prop where
  /-- `‖f_r‖_∞ + sup_t ‖f_r(t)‖_{L²(P_t)} + 𝖲(d_Pf_r) ≤ ae_r`. The first supremum is over all points
  of the face and the second one over the closed time interval. -/
  value : ∀ (r : ℕ) (v : ℝ) (θ : Sphere), (⨆ q ∈ X.sheet v θ, ‖X.f r q θ‖ₑ) +
      (⨆ t ∈ Icc 0 S, eLpNorm (fun x => X.f r (t,x) θ) 2 (X.area t v θ)) +
      (X.charts.chart θ).faceR v (fun q => X.phase.size q θ
        (one (X.phase.gradP θ (fun q => X.f r q θ) q))) ≤ ENNReal.ofReal (a * X.e r)
  /-- `‖Lf_r‖₂ + ‖Lf_r‖₃ + ‖∇Lf_r‖_{3/2} ≤ ae_r`. -/
  source : ∀ (r : ℕ) (v : ℝ) (θ : Sphere),
    eLpNorm (fun q => X.symbolRate r q θ) 2 (X.faceMeasure v θ) +
      eLpNorm (fun q => X.symbolRate r q θ) 3 (X.faceMeasure v θ) +
      eLpNorm (X.opticalSlab.gradLength fun q => X.symbolRate r q θ) (3/2) (X.faceMeasure v θ) ≤
        ENNReal.ofReal (a * X.e r)
  /-- `‖∇τ‖₂ + ‖d_P(k(N,N))‖₂ + ‖χ(0)‖_{L⁴(dA₀)} ≤ aη`. -/
  first : ∀ (v : ℝ) (θ : Sphere),
    eLpNorm (X.opticalSlab.gradLength fun q => X.tau q θ) 2 (X.faceMeasure v θ) +
      eLpNorm (fun q => X.phase.size q θ (one (X.phase.gradP θ
        (fun q => X.datum.slab.k q (X.N q θ) (X.N q θ)) q))) 2 (X.faceMeasure v θ) +
      eLpNorm (fun x => X.phase.size (0,x) θ (two (X.phase.jet (0,x) θ).chi)) 4 (X.area 0 v θ) ≤
        ENNReal.ofReal (a * η)

theorem SignedPrefix.CutEstimates.mono {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {a a' : ℝ} (h : X.CutEstimates a) (ha : a ≤ a') : X.CutEstimates a' where
  value r v θ := (h.value r v θ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ha (X.e_pos r).le))
  source r v θ := (h.source r v θ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ha (X.e_pos r).le))
  first v θ := (h.first v θ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ha X.size.1.le))

namespace PrefixHeat

/-! ### The derivative of `k(N,N)` -/

/-- `2k(N,N) = d + ν₀` gives `|d_P(k(N,N))| ≤ (|d_Pd| + |d_Pν₀|)/2`. -/
theorem second_slope {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (θ : Sphere) {q : ℝ × Space} (hq : q.1 ∈ J.carrier) :
    P.size q θ (one (P.gradP θ (fun q => D.k q (PhaseSlab.normal P q θ)
        (PhaseSlab.normal P q θ)) q)) ≤
      1/2 * (P.size q θ (one (P.gradP θ (fun q => (P.jet q θ).d) q)) +
        P.size q θ (one (P.gradP θ (fun q => (P.jet q θ).nu) q))) := by
  have hm : q ∈ side J.carrier Space := ⟨hq,mem_univ _⟩
  have hd := (function_contDiff (PhaseSlab.joint_slab (joint_d (P := P))
    (mem_univ θ))).differentiableOn (by simp) q hm
  have hν := (function_contDiff (PhaseSlab.joint_slab (joint_nu (P := P))
    (mem_univ θ))).differentiableOn (by simp) q hm
  have e : (fun q => D.k q (PhaseSlab.normal P q θ) (PhaseSlab.normal P q θ)) =
      fun q => (1/2:ℝ) * ((P.jet q θ).d + (P.jet q θ).nu) := funext fun q => by
    have h : (P.jet q θ).delta = D.k q (PhaseSlab.normal P q θ) (PhaseSlab.normal P q θ) := rfl
    rw [← h,Jet.d,Jet.nu]
    ring
  have h₁ : diff (E := Space) J (fun q => (1/2:ℝ) * ((P.jet q θ).d + (P.jet q θ).nu)) q =
      (1/2:ℝ) • (diff (E := Space) J (fun q => (P.jet q θ).d) q +
        diff (E := Space) J (fun q => (P.jet q θ).nu) q) := by
    have hu := Canonical.unique_side D q hm
    exact (fderivWithin_const_mul hu (hd.add hν) (1/2:ℝ)).trans
      (congrArg ((1/2:ℝ) • ·) (fderivWithin_fun_add hu hd hν))
  have h₂ : P.gradP θ (fun q => (1/2:ℝ) * ((P.jet q θ).d + (P.jet q θ).nu)) q =
      (1/2:ℝ) • (P.gradP θ (fun q => (P.jet q θ).d) q +
        P.gradP θ (fun q => (P.jet q θ).nu) q) := by
    rw [PositivePhase.gradP,h₁]
    rfl
  rw [e,h₂,map_smul,map_add,P.size_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left (P.size_add _ _) (by norm_num)

/-- The length of the screen differential of a jointly smooth function is continuous on the slab. -/
theorem slope_continuous {S K : ℝ} (B : BufferSlab S K) {f : ℝ × Space → Sphere → ℝ}
    (hf : B.phase.JointFunction f) (θ : Sphere) : ContinuousOn (fun q =>
      B.phase.size q θ (one (B.phase.gradP θ (fun q => f q θ) q))) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B (gradP_screen hf)) θ

section Prefix
variable {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η} {Kf Raff K₀ : ℝ}
    (h : X.FaceInput Kf Raff) (v : ℝ) (θ : Sphere)
include h

/-- `d_P(k(N,N))` on a face, from the face input for `d` and the bound for `ν₀`. -/
theorem second_two (hν : X.faceNorm v θ (fun q => X.phase.size q θ
      (one (X.phase.gradP θ (fun q => (X.phase.jet q θ).nu) q))) ≤ ENNReal.ofReal (K₀ * η))
    (hK₀ : 0 ≤ K₀) : eLpNorm (fun q => X.phase.size q θ (one (X.phase.gradP θ
      (fun q => X.datum.slab.k q (X.N q θ) (X.N q θ)) q))) 2 (X.faceMeasure v θ) ≤
        ENNReal.ofReal ((Kf + K₀) * η) := by
  have hη := X.size.1.le
  have s₁ := prefix_measurable h (slope_continuous (prefixSlab h)
    (f := fun q θ => ((prefixSlab h).phase.jet q θ).d) joint_d θ) v θ
  have s₂ := prefix_measurable h (slope_continuous (prefixSlab h)
    (f := fun q θ => ((prefixSlab h).phase.jet q θ).nu) joint_nu θ) v θ
  have h₁ : NormBound (X.faceMeasure v θ) 2 (fun q => X.phase.size q θ
      (one (X.phase.gradP θ (fun q => (X.phase.jet q θ).d) q))) (Kf * η) := by
    refine ⟨mul_nonneg h.pos.le hη,s₁,?_⟩
    have h₂ := (prefix_sectionD h v (θ := θ)).symm.trans_le
      ((le_add_self.trans (le_self_add.trans le_self_add)).trans (h.first .d v θ))
    exact h₂
  have h₂ : NormBound (X.faceMeasure v θ) 2 (fun q => X.phase.size q θ
      (one (X.phase.gradP θ (fun q => (X.phase.jet q θ).nu) q))) (K₀ * η) :=
    ⟨mul_nonneg hK₀ hη,s₂,hν⟩
  have h₃ := (h₁.add h₂ one_le_two).scale (a := 1/2) (by norm_num)
  refine (eLpNorm_mono_ae_real ((prefix_ae v θ).mono fun q hq => ?_)).trans
    (h₃.le.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [Real.norm_of_nonneg (X.phase.size_nonneg _)]
    exact second_slope X.phase θ hq
  · have h₄ := h₁.nonneg
    have h₅ := h₂.nonneg
    linarith

end Prefix

private theorem sum_three {a b c : ℝ≥0∞} {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : a ≤ ENNReal.ofReal x) (h₂ : b ≤ ENNReal.ofReal y) (h₃ : c ≤ ENNReal.ofReal z)
    (h : x + y + z ≤ w) : a + b + c ≤ ENNReal.ofReal w := by
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  rw [← ENNReal.ofReal_add hx hy,← ENNReal.ofReal_add (add_nonneg hx hy) hz]
  exact ENNReal.ofReal_le_ofReal h

/-- The displays of `st:fd147-3:cut-heat`. The constant follows `K_f`, `K₀` and the radius R of the
cutoff. It serves every height, size and signed prefix with that radius, thus every chart constant,
every system of caps and both branches. -/
theorem exists_cutEstimates {Kf K₀ : ℝ} (hK : 1 ≤ Kf) (hK₀ : 1 ≤ K₀) (R : ℝ) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ {C : PrefixChoices p}, C.R = R → ∀ {S η : ℝ} {X : SignedPrefix C S η}
      {Raff : ℝ}, X.FaceInput Kf Raff → (∀ θ, AngleBounds X K₀ θ) →
      (∀ v θ, X.faceNorm v θ (fun q => X.phase.size q θ
        (one (X.phase.gradP θ (fun q => (X.phase.jet q θ).nu) q))) ≤ ENNReal.ofReal (K₀ * η)) →
      (∀ v θ, eLpNorm (fun x => ordinaryLength X.phase θ .chi (0,x)) 4 (X.area 0 v θ) ≤
        ENNReal.ofReal (K₀ * η)) → X.CutEstimates a := by
  obtain ⟨c₀,Cw,hc₀,hCw,hcut⟩ := exists_sourceConstants (p := p) hK
  have hk₀ : 0 ≤ K₀ := zero_le_one.trans hK₀
  have hkf : 0 ≤ Kf := zero_le_one.trans hK
  obtain ⟨g₁,g₂,g₃⟩ := firstConstant_ge hK hk₀
  have hF : 0 ≤ firstConstant hK K₀ := hk₀.trans g₁
  have hM : 0 ≤ majorantConstant hK K₀ := by
    rw [majorantConstant]
    positivity
  have hB : 0 ≤ 1 + 4 * Real.pi * Kf ^ 3 * R ^ 2 := by
    have := Real.pi_pos
    positivity
  set a₁ := K₀ + 2 * Kf ^ 2 + c₀ * Cw * (1 + K₀) * Kf with e₁
  set a₂ := c₀ * Cw * (3 * K₀ ^ 2 + 2 * K₀) with e₂
  set a₃ := 3 * K₀ * (c₀ * Cw) * majorantConstant hK K₀ *
    (1 + 4 * Real.pi * Kf ^ 3 * R ^ 2 + K₀) + c₀ * Cw * (K₀ * firstConstant hK K₀) with e₃
  set a₄ := firstConstant hK K₀ + (Kf + K₀) + K₀ with e₄
  have h₁ : 0 ≤ a₁ := by positivity
  have h₂ : 0 ≤ a₂ := by positivity
  have h₃ : 0 ≤ a₃ := by positivity
  have h₄ : 0 ≤ a₄ := by positivity
  refine ⟨1 + a₁ + 2 * a₂ + a₃ + a₄,by linarith,?_⟩
  intro C hR S η X Raff h hθ hν hχ
  have hη := X.size.1.le
  have H := hcut h
  refine ⟨fun r v θ => ?_,fun r v θ => ?_,fun v θ => ?_⟩
  · have he := (X.e_pos r).le
    refine sum_three (x := K₀ * X.e r) (y := 2 * Kf ^ 2 * X.e r)
      (z := c₀ * Cw * (1 + K₀) * Kf * X.e r) (by positivity) (by positivity) (by positivity)
        (iSup₂_le fun q hq => ?_) (iSup₂_le fun t ht => symbol_section h r v θ ht)
          (slope_ray h r v θ (hθ θ) hK₀ H) ?_
    · rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((symbol_value r hq.1 θ).2 ((hθ θ).trace q hq.1))
    · calc _ = a₁ * X.e r := by rw [e₁]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he
  · haveI := holder_six
    haveI := holder_four
    have he := (X.e_pos r).le
    have e : (fun q => X.symbolRate r q θ) = fun q => prefixSource X r 0 q θ :=
      funext fun q => by
        rw [prefixSource,zero_mul,add_zero]
        rfl
    have b₁ := prefix_source_bound h (hθ θ) hK₀ H r (ϖ := 0) (by simp) v (s := 2) (t := 4)
      (by norm_num) (by simp) (by simp)
    have b₂ := prefix_source_bound h (hθ θ) hK₀ H r (ϖ := 0) (by simp) v (s := 3) (t := 6)
      (by norm_num) (by simp) (by simp)
    have b₃ := prefix_gradient_bound h (hθ θ) hK₀ H r (ϖ := 0) (by simp) v
    rw [ballArea,hR] at b₃
    rw [e]
    refine sum_three (mul_nonneg h₂ he) (mul_nonneg h₂ he) (mul_nonneg h₃ he) b₁.le b₂.le b₃.le ?_
    calc _ = (2 * a₂ + a₃) * X.e r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he
  · have b₁ := (prefix_shear h (hθ θ) v).2.weaken (mul_le_mul_of_nonneg_right g₂ hη)
    refine sum_three (mul_nonneg hF hη) (mul_nonneg (add_nonneg hkf hk₀) hη)
      (mul_nonneg hk₀ hη) b₁.le (second_two h v θ (hν v θ) hk₀) (hχ v θ) ?_
    calc _ = a₄ * η := by rw [e₄]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hη

end PrefixHeat

end Curvature.Aggregation
