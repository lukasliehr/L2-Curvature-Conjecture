import Curvature.AngularCutoff.Weights
import Curvature.Optical.PhaseSlab.Faces
import Curvature.Optical.PhaseSlab.SliceGradient

/-!
# Cut scalar weights

`st:fm115-1:cut-weight-inputs` and `st:a19-angular-symbol:weights`. The norms at one angle are the
suprema over the sections with `dA_t` and over the faces with `dt dA_t`. The weight is
`F = ι H(b) τ` with `H(s) = s^a(s-1)^p`, and `|H| + |H'| ≤ C_a κ₀^p` on `|s-1| ≤ κ₀/2`. The product
rule bounds both derivatives, and the arc bound for b gives the increment on the target section.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD line line_zero line_deriv angularD_of_line)
open Metric (closedBall)

variable {S : ℝ}

namespace OpticalSlab

variable (Q : OpticalSlab S Space)

/-- The supremum over all levels of the `Lᵖ(dt dA_t)` norms on the faces at the angle ω. -/
def ownNorm (p : ℝ≥0∞) (θ : Sphere) (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ v, eLpNorm F p (face Q.phase v θ)

/-- The supremum over all times and levels of the `Lᵖ(dA_t)` norms on the sections. -/
def secNorm (p : ℝ≥0∞) (θ : Sphere) (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 S, ⨆ v, eLpNorm (fun x => F (t,x)) p (sectionArea Q.phase t v θ)

/-- The physical length `|∇f|` of the slice gradient. -/
def gradLength (f : ℝ × Space → ℝ) (p : ℝ × Space) : ℝ := Q.slab.length p (Q.slab.grad p f)

variable {Q} {p : ℝ≥0∞} {θ : Sphere} {F G : ℝ × Space → ℝ≥0∞}

theorem face_mem (v : ℝ) (θ : Sphere) :
    ∀ᵐ q ∂face Q.phase v θ, q ∈ Icc 0 S ×ˢ (univ : Set Space) := by
  filter_upwards [face_ae Q.phase (mem_univ θ) v] with q hq using ⟨hq.1,mem_univ _⟩

theorem section_le_secNorm {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) :
    eLpNorm (fun x => F (t,x)) p (sectionArea Q.phase t v θ) ≤ Q.secNorm p θ F :=
  (le_iSup (fun v => eLpNorm (fun x => F (t,x)) p (sectionArea Q.phase t v θ)) v).trans
    (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => ⨆ v,
      eLpNorm (fun x => F (t,x)) p (sectionArea Q.phase t v θ)) t ht)

theorem secNorm_le {C : ℝ≥0∞} (h : ∀ t ∈ Icc 0 S, ∀ v,
    eLpNorm (fun x => F (t,x)) p (sectionArea Q.phase t v θ) ≤ C) : Q.secNorm p θ F ≤ C :=
  iSup₂_le fun t ht => iSup_le (h t ht)

/-- The face norms are bounded by the section norms for every finite exponent, by Tonelli's formula
and `S ≤ 1`, for a function which is Borel on the slab. -/
theorem ownNorm_le_secNorm (hS : S ≤ 1) (hp : p ≠ 0) (hp' : p ≠ ⊤)
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F)) :
    Q.ownNorm p θ F ≤ Q.secNorm p θ F := by
  classical
  obtain ⟨G,hG⟩ : ∃ G, G = (Icc (0:ℝ) S ×ˢ (univ : Set Space)).indicator F := ⟨_,rfl⟩
  have hU : MeasurableSet (Icc (0:ℝ) S ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  have hGm : Measurable G := by
    refine measurable_of_restrict_of_restrict_compl hU ?_ ?_
    · rw [hG,show (Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict (indicator _ F) =
        (Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F from funext fun q => indicator_of_mem q.2 F]
      exact hF
    · rw [hG,show (Icc (0:ℝ) S ×ˢ (univ : Set Space))ᶜ.restrict (indicator _ F) = fun _ => 0 from
        funext fun q => indicator_of_notMem q.2 F]
      exact measurable_const
  have he {q : ℝ × Space} (hq : q ∈ Icc 0 S ×ˢ (univ : Set Space)) : G q = F q := by
    rw [hG,indicator_of_mem hq]
  refine iSup_le fun v => ?_
  have h0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm : Measurable fun q => ‖G q‖ₑ ^ p.toReal := hGm.enorm.pow_const _
  have h1 : ∫⁻ q, ‖G q‖ₑ ^ p.toReal ∂face Q.phase v θ ≤ Q.secNorm p θ F ^ p.toReal := by
    rw [lintegral_face Q.phase hm v θ]
    calc _ ≤ ∫⁻ _ in Icc 0 S, Q.secNorm p θ F ^ p.toReal := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have h2 := section_le_secNorm (Q := Q) (p := p) (θ := θ) (F := F) ht v
          have h3 := ENNReal.rpow_le_rpow h2 h0.le
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',← ENNReal.rpow_mul,
            one_div_mul_cancel h0.ne',ENNReal.rpow_one] at h3
          refine le_of_eq_of_le (lintegral_congr fun x => ?_) h3
          rw [he (q := (t,x)) ⟨ht,mem_univ _⟩]
      _ = Q.secNorm p θ F ^ p.toReal * ENNReal.ofReal S := by
          rw [setLIntegral_const,Real.volume_Icc,sub_zero]
      _ ≤ _ := by
          refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hS) _).trans_eq ?_
          rw [ENNReal.ofReal_one,mul_one]
  have h4 : eLpNorm F p (face Q.phase v θ) = eLpNorm G p (face Q.phase v θ) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [face_mem v θ] with q hq using (he hq).symm
  rw [h4,eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  refine (ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr h0.le)).trans_eq ?_
  rw [← ENNReal.rpow_mul,mul_one_div_cancel h0.ne',ENNReal.rpow_one]

end OpticalSlab

/-- Definition `st:fm115-1:cut-weight-inputs`, with `κ₀ = 1/64` and `β = b - 1`. The slab is a
smooth normal product over `[0,S] × ℝ³` with a smooth phase `Tu = |∇u| > 0`. The lapse and the
expansion are smooth up to the caps, see `joint_b` and `joint_tau`, and on the open interior they
are the fields of the optical function, see `onOpen_b` and `onOpen_tau`. -/
structure CutInput (Q : OpticalSlab S Space) (Λ : ℝ) (ι : Space → ℝ) (C₀ CK cF η : ℝ) : Prop where
  S_le : S ≤ 1
  lower : ∀ t ∈ Icc 0 S, ∀ x v : Space, Λ⁻¹ * ‖v‖^2 ≤ Q.slab.slice (t,x) v v
  upper : ∀ t ∈ Icc 0 S, ∀ x v : Space, Q.slab.slice (t,x) v v ≤ Λ * ‖v‖^2
  lapse : ∀ t ∈ Icc 0 S, ∀ x, Q.slab.n (t,x) ∈ Icc (1/2 : ℝ) 1
  one_le_C₀ : 1 ≤ C₀
  one_le_CK : 1 ≤ CK
  cF_mem : cF ∈ Ioc (0:ℝ) (1/2)
  η_mem : η ∈ Ioc (0:ℝ) 1
  ι_smooth : ContDiff ℝ ∞ ι
  ι_mem : ∀ x, ι x ∈ Icc (0:ℝ) 1
  ι_support : ∃ r, Function.support ι ⊆ closedBall 0 r
  β_le : ∀ t ∈ Icc 0 S, ∀ x θ, |Q.phase.b (t,x) θ - 1| ≤ (1/64)/2
  db_le : ∀ t ∈ Icc 0 S, ∀ x θ, ‖angularD (Q.phase.b (t,x)) θ‖ ≤ C₀
  tau_le : ∀ t ∈ Icc 0 S, ∀ x θ, |tau Q.phase (t,x) θ| ≤ C₀*η
  dι_le : ∀ t ∈ Icc 0 S, ∀ x, Q.gradLength (fun q => ι q.2) (t,x) ≤ CK
  section_le : ∀ θ, ∀ t ∈ Icc 0 S, ∀ v,
    eLpNorm (fun x => tau Q.phase (t,x) θ) 2 (sectionArea Q.phase t v θ) +
      eLpNorm (fun x => Q.gradLength (fun q => tau Q.phase q θ) (t,x)) 2
        (sectionArea Q.phase t v θ) +
      eLpNorm (fun x => angularD (tau Q.phase (t,x)) θ) 2 (sectionArea Q.phase t v θ) +
      eLpNorm (fun x => Q.gradLength (fun q => Q.phase.b q θ) (t,x)) 2
        (sectionArea Q.phase t v θ) ≤ ENNReal.ofReal (CK*η)
  increment_le : ∀ θ ν : Sphere, ‖θ.val - ν.val‖ ≤ cF → ∀ t ∈ Icc 0 S, ∀ v,
    eLpNorm (fun x => tau Q.phase (t,x) θ - tau Q.phase (t,x) ν) 2 (sectionArea Q.phase t v θ) ≤
      ENNReal.ofReal (CK*η*‖θ.val - ν.val‖)

/-- The cut scalar weight `F = ι b^a τ β^n`, with `β^0 = 1` also at zero. -/
def cutWeight (Q : OpticalSlab S Space) (ι : Space → ℝ) (a : ℝ) (n : ℕ) (p : ℝ × Space)
    (θ : Sphere) : ℝ :=
  ι p.2 * Q.phase.b p θ ^ a * tau Q.phase p θ * (Q.phase.b p θ - 1)^n

/-- The factor `H(s) = s^a(s-1)^n` and its derivative are bounded by `Kκ₀^n` for `|s-1| ≤ κ₀/2`,
with a constant depending only on `a`. -/
theorem factor_bounds (a : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ), ∃ H' : ℝ → ℝ,
    ∀ s, |s - 1| ≤ (1/64)/2 → |s^a * (s-1)^n| ≤ K * (1/64)^n ∧ |H' s| ≤ K * (1/64)^n ∧
      HasDerivAt (fun s : ℝ => s^a * (s-1)^n) (H' s) s := by
  obtain ⟨C,hC,hp⟩ := AngularCutoff.Weights.powers
  have hc (r : ℝ) : ∃ M, ∀ s ∈ Icc (1/2:ℝ) 2, |s^r| ≤ M := by
    refine isCompact_Icc.exists_bound_of_continuousOn (f := fun s : ℝ => s^r)
      (continuousOn_id.rpow_const fun s hs => Or.inl ?_)
    have h : (0:ℝ) < s := by linarith [hs.1]
    exact h.ne'
  obtain ⟨M₀,h0⟩ := hc a
  obtain ⟨M₁,h1⟩ := hc (a-1)
  have hm : (1:ℝ) ∈ Icc (1/2:ℝ) 2 := ⟨by norm_num,by norm_num⟩
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (h0 1 hm)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (h1 1 hm)
  refine ⟨1 + (M₀ + |a| * M₁) * C,by nlinarith [mul_nonneg (abs_nonneg a) hM₁],fun n =>
    ⟨fun s => a * s^(a-1) * (s-1)^n + s^a * (n * (s-1)^(n-1)),fun s hs => ?_⟩⟩
  have hI : s ∈ Icc (1/2:ℝ) 2 := by
    rw [abs_le] at hs
    constructor <;> linarith [hs.1,hs.2]
  obtain ⟨e0,e1,-⟩ := AngularCutoff.Weights.lapse_eval n s
  have hb := hp n s hs
  rw [e0,e1] at hb
  have hκ : (0:ℝ) < (1/64)^n := by positivity
  have b0 : |(s-1)^n| ≤ C * (1/64)^n := by
    linarith [abs_nonneg ((n:ℝ) * (s-1)^(n-1)),abs_nonneg ((AngularCutoff.Weights.volume n).eval s),
      abs_nonneg ((AngularCutoff.Weights.volume n).derivative.eval s)]
  have b1 : |(n:ℝ) * (s-1)^(n-1)| ≤ C * (1/64)^n := by
    linarith [abs_nonneg ((s-1)^n),abs_nonneg ((AngularCutoff.Weights.volume n).eval s),
      abs_nonneg ((AngularCutoff.Weights.volume n).derivative.eval s)]
  have hX : 0 ≤ C * (1/64)^n := by positivity
  have hs0 : 0 < s := by linarith [hI.1]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    calc |s^a| * |(s-1)^n| ≤ M₀ * (C * (1/64)^n) :=
          mul_le_mul (h0 s hI) b0 (abs_nonneg _) hM₀
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg a) hM₁) hX]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul (s^a)]
    calc |a| * |s^(a-1)| * |(s-1)^n| + |s^a| * |(n:ℝ) * (s-1)^(n-1)|
        ≤ |a| * M₁ * (C * (1/64)^n) + M₀ * (C * (1/64)^n) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (h1 s hI) (abs_nonneg a)) b0
            (abs_nonneg _) (mul_nonneg (abs_nonneg a) hM₁))
            (mul_le_mul (h0 s hI) b1 (abs_nonneg _) hM₀)
      _ ≤ _ := by nlinarith
  · have h2 := (Real.hasDerivAt_rpow_const (x := s) (p := a) (Or.inl hs0.ne')).fun_mul
      (((hasDerivAt_id' s).sub_const 1).fun_pow n)
    exact h2.congr_deriv (by ring)

section Weights

variable {Q : OpticalSlab S Space} {Λ C₀ CK cF η : ℝ} {ι : Space → ℝ}
    (h : CutInput Q Λ ι C₀ CK cF η)
include h

namespace CutInput

/-- The null lapse has increments at most `(π/2)C₀|θ-ν|`. -/
theorem b_increment {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ ν : Sphere) :
    |Q.phase.b (t,x) θ - Q.phase.b (t,x) ν| ≤ C₀ * (π/2 * ‖θ.val - ν.val‖) := by
  have hb : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (Q.phase.b (t,x)) := fun ν =>
    lapse_smooth Q.phase ht (mem_univ ν)
  have h1 := Initial.RoundCaps.increment (hb.of_le (by simp)) (K := C₀) (fun w => by
    have h2 := h.db_le t ht x w
    have he : Initial.RoundCaps.differential (Q.phase.b (t,x)) w = angularD (Q.phase.b (t,x)) w :=
      ContinuousLinearMap.ext fun e => (angularD_radial hb.contMDiffAt e).symm
    rwa [he]) ν θ
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h.one_le_C₀))
  have h3 := Initial.RoundCaps.dist_le ν θ
  rwa [Subtype.dist_eq,dist_eq_norm] at h3

variable {a E : ℝ} {n : ℕ} {H' : ℝ → ℝ} (hH : ∀ s, |s - 1| ≤ (1/64)/2 → |s^a * (s-1)^n| ≤ E ∧
    |H' s| ≤ E ∧ HasDerivAt (fun s : ℝ => s^a * (s-1)^n) (H' s) s)
include hH

omit h in
theorem factor_nonneg : 0 ≤ E := (abs_nonneg _).trans (hH 1 (by norm_num)).1

omit h hH in
theorem weight_eq (p : ℝ × Space) (θ : Sphere) : cutWeight Q ι a n p θ =
    ι p.2 * (Q.phase.b p θ ^ a * (Q.phase.b p θ - 1)^n) * tau Q.phase p θ := by
  rw [cutWeight]
  ring

theorem weight_le {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    |cutWeight Q ι a n (t,x) θ| ≤ E * (C₀ * η) := by
  have hE := factor_nonneg hH
  rw [weight_eq,abs_mul,abs_mul,abs_of_nonneg (h.ι_mem x).1]
  refine mul_le_mul ?_ (h.tau_le t ht x θ) (abs_nonneg _) hE
  calc ι x * _ ≤ 1 * E := mul_le_mul (h.ι_mem x).2 (hH _ (h.β_le t ht x θ)).1 (abs_nonneg _)
        zero_le_one
    _ = E := one_mul E

/-- The slice gradient of the weight, `(∇ι)τH(b) + ι(∇τ)H(b) + ιτH'(b)∇b`. -/
theorem weight_grad {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    Q.gradLength (fun q => cutWeight Q ι a n q θ) (t,x) ≤ E * C₀ * CK *
      (|tau Q.phase (t,x) θ| + Q.gradLength (fun q => tau Q.phase q θ) (t,x) +
        Q.gradLength (fun q => Q.phase.b q θ) (t,x)) := by
  have hE := factor_nonneg hH
  obtain ⟨h1,h2,h3⟩ := hH _ (h.β_le t ht x θ)
  have hb : ContDiff ℝ ∞ fun x => Q.phase.b (t,x) θ :=
    (PositivePhase.slice_smooth (joint_slab joint_b (mem_univ θ)) ht).contDiff
  have hτ : ContDiff ℝ ∞ fun x => tau Q.phase (t,x) θ :=
    (PositivePhase.slice_smooth (joint_slab (joint_tau Q.phase) (mem_univ θ)) ht).contDiff
  have d1 := (h.ι_smooth.differentiable (by simp) x).hasFDerivAt
  have d2 := (hb.differentiable (by simp) x).hasFDerivAt
  have d3 := (hτ.differentiable (by simp) x).hasFDerivAt
  have d4 := (d1.fun_mul (h3.comp_hasFDerivAt x d2)).fun_mul d3
  have he : (fun x => cutWeight Q ι a n (t,x) θ) = fun x =>
      ι x * ((fun s : ℝ => s^a * (s-1)^n) ∘ fun x => Q.phase.b (t,x) θ) x * tau Q.phase (t,x) θ :=
    funext fun x => weight_eq (t,x) θ
  have hg : Q.slab.grad (t,x) (fun q => cutWeight Q ι a n q θ) =
      (ι x * (Q.phase.b (t,x) θ ^ a * (Q.phase.b (t,x) θ - 1)^n)) •
        Q.slab.grad (t,x) (fun q => tau Q.phase q θ) +
      ((tau Q.phase (t,x) θ * ι x * H' (Q.phase.b (t,x) θ)) •
        Q.slab.grad (t,x) (fun q => Q.phase.b q θ) +
      (tau Q.phase (t,x) θ * (Q.phase.b (t,x) θ ^ a * (Q.phase.b (t,x) θ - 1)^n)) •
        Q.slab.grad (t,x) (fun q => ι q.2)) := by
    rw [grad_eq,grad_eq,grad_eq,grad_eq,← map_smul,← map_smul,← map_smul,← map_add,← map_add,he,
      d4.fderiv]
    refine congrArg _ ?_
    simp only [Function.comp_apply,smul_add,smul_smul]
    ring_nf
  have hl := length_add_le (D := Q.slab) (p := (t,x)) ht
  have h0 (f : ℝ × Space → ℝ) : 0 ≤ Q.gradLength f (t,x) := Real.sqrt_nonneg _
  have c1 : |ι x * (Q.phase.b (t,x) θ ^ a * (Q.phase.b (t,x) θ - 1)^n)| ≤ E := by
    rw [abs_mul,abs_of_nonneg (h.ι_mem x).1]
    exact (mul_le_mul (h.ι_mem x).2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
  have hτ' : |tau Q.phase (t,x) θ| ≤ C₀ := (h.tau_le t ht x θ).trans
    (mul_le_of_le_one_right (zero_le_one.trans h.one_le_C₀) h.η_mem.2)
  have c2 : |tau Q.phase (t,x) θ * ι x * H' (Q.phase.b (t,x) θ)| ≤ C₀ * E := by
    rw [abs_mul,abs_mul,abs_of_nonneg (h.ι_mem x).1]
    refine mul_le_mul ?_ h2 (abs_nonneg _) (zero_le_one.trans h.one_le_C₀)
    exact (mul_le_mul hτ' (h.ι_mem x).2 (h.ι_mem x).1 (zero_le_one.trans h.one_le_C₀)).trans_eq
      (mul_one C₀)
  have hC := h.one_le_C₀
  have hK := h.one_le_CK
  calc Q.gradLength (fun q => cutWeight Q ι a n q θ) (t,x)
      ≤ E * Q.gradLength (fun q => tau Q.phase q θ) (t,x) +
          (C₀ * E * Q.gradLength (fun q => Q.phase.b q θ) (t,x) +
            |tau Q.phase (t,x) θ| * E * CK) := by
        rw [OpticalSlab.gradLength,hg]
        refine (hl _ _).trans (add_le_add ?_ ((hl _ _).trans (add_le_add ?_ ?_)))
        · rw [length_smul]
          exact mul_le_mul_of_nonneg_right c1 (h0 _)
        · rw [length_smul]
          exact mul_le_mul_of_nonneg_right c2 (h0 _)
        · rw [length_smul,abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (h.dι_le t ht x) (h0 _)
            (mul_nonneg (abs_nonneg _) hE)
    _ ≤ _ := by
        have k0 := h0 fun q => tau Q.phase q θ
        have k1 := h0 fun q => Q.phase.b q θ
        have k2 := abs_nonneg (tau Q.phase (t,x) θ)
        have k3 : 1 ≤ C₀ * CK := one_le_mul_of_one_le_of_one_le hC hK
        have k4 : C₀ ≤ C₀ * CK := le_mul_of_one_le_right (by linarith) hK
        have k5 : CK ≤ C₀ * CK := le_mul_of_one_le_left (by linarith) hC
        have m0 := mul_le_mul_of_nonneg_right k3 (mul_nonneg hE k0)
        have m1 := mul_le_mul_of_nonneg_right k4 (mul_nonneg hE k1)
        have m2 := mul_le_mul_of_nonneg_right k5 (mul_nonneg hE k2)
        linarith

/-- The angular differential of the weight, `ι(d_ωτ)H(b) + ιτH'(b)d_ωb`. -/
theorem weight_angular {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    ‖angularD (cutWeight Q ι a n (t,x)) θ‖ ≤ E * C₀ * CK *
      (|tau Q.phase (t,x) θ| + ‖angularD (tau Q.phase (t,x)) θ‖) := by
  have hE := factor_nonneg hH
  obtain ⟨h1,h2,h3⟩ := hH _ (h.β_le t ht x θ)
  have hb : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (Q.phase.b (t,x)) θ :=
    (lapse_smooth Q.phase (p := (t,x)) ht (mem_univ θ)).mdifferentiableAt (by simp)
  have hτ : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (tau Q.phase (t,x)) θ :=
    (joint_angle (joint_tau Q.phase) (p := (t,x)) ht (mem_univ θ)).mdifferentiableAt (by simp)
  have he : cutWeight Q ι a n (t,x) = fun θ =>
      ι x * ((fun s : ℝ => s^a * (s-1)^n) ∘ Q.phase.b (t,x)) θ * tau Q.phase (t,x) θ :=
    funext fun θ => weight_eq (t,x) θ
  have hm : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (cutWeight Q ι a n (t,x)) θ := by
    rw [he]
    exact (mdifferentiableAt_const.mul (h3.differentiableAt.mdifferentiableAt.comp θ hb)).mul hτ
  have hd : angularD (cutWeight Q ι a n (t,x)) θ =
      (ι x * (Q.phase.b (t,x) θ ^ a * (Q.phase.b (t,x) θ - 1)^n)) •
        angularD (tau Q.phase (t,x)) θ +
      (tau Q.phase (t,x) θ * ι x * H' (Q.phase.b (t,x) θ)) • angularD (Q.phase.b (t,x)) θ := by
    refine ContinuousLinearMap.ext fun v => angularD_of_line hm ?_
    have k1 := line_deriv hb v
    have k2 := line_deriv hτ v
    have h3' : HasDerivAt (fun s : ℝ => s^a * (s-1)^n) (H' (Q.phase.b (t,x) θ))
        (Q.phase.b (t,x) (line θ v 0)) := by rwa [line_zero]
    have k3 := ((h3'.comp (0:ℝ) k1).const_mul (ι x)).fun_mul k2
    rw [he]
    refine k3.congr_deriv ?_
    simp only [Function.comp_apply,line_zero,add_apply,smul_apply,smul_eq_mul]
    ring
  have hτ' : |tau Q.phase (t,x) θ| ≤ C₀ := (h.tau_le t ht x θ).trans
    (mul_le_of_le_one_right (zero_le_one.trans h.one_le_C₀) h.η_mem.2)
  have hC := h.one_le_C₀
  have hK := h.one_le_CK
  have hι := h.ι_mem x
  calc ‖angularD (cutWeight Q ι a n (t,x)) θ‖
      ≤ E * ‖angularD (tau Q.phase (t,x)) θ‖ + |tau Q.phase (t,x) θ| * E * C₀ := by
        rw [hd]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hι.1]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (mul_le_mul hι.2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
        · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hι.1]
          refine mul_le_mul (mul_le_mul ?_ h2 (abs_nonneg _) (abs_nonneg _)) (h.db_le t ht x θ)
            (norm_nonneg _) (mul_nonneg (abs_nonneg _) hE)
          exact mul_le_of_le_one_right (abs_nonneg _) hι.2
    _ ≤ _ := by
        have k0 := norm_nonneg (angularD (tau Q.phase (t,x)) θ)
        have k2 := abs_nonneg (tau Q.phase (t,x) θ)
        have k3 : 1 ≤ C₀ * CK := one_le_mul_of_one_le_of_one_le hC hK
        have k4 : C₀ ≤ C₀ * CK := le_mul_of_one_le_right (by linarith) hK
        have m0 := mul_le_mul_of_nonneg_right k3 (mul_nonneg hE k0)
        have m1 := mul_le_mul_of_nonneg_right k4 (mul_nonneg hE k2)
        linarith

/-- The increment of the weight, `ι[H(b_ν)(τ_ω-τ_ν) + τ_ω(H(b_ω)-H(b_ν))]`. -/
theorem weight_increment {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ ν : Sphere) :
    |cutWeight Q ι a n (t,x) θ - cutWeight Q ι a n (t,x) ν| ≤
      E * |tau Q.phase (t,x) θ - tau Q.phase (t,x) ν| +
        E * (C₀ * (π/2 * ‖θ.val - ν.val‖)) * |tau Q.phase (t,x) θ| := by
  have hE := factor_nonneg hH
  have hθ := h.β_le t ht x θ
  have hν := h.β_le t ht x ν
  have hι := h.ι_mem x
  have hc : Convex ℝ {s : ℝ | |s - 1| ≤ (1/64)/2} := by
    have : {s : ℝ | |s - 1| ≤ (1/64)/2} = closedBall 1 ((1/64)/2) :=
      Set.ext fun s => by rw [mem_setOf_eq,Metric.mem_closedBall,Real.dist_eq]
    rw [this]
    exact convex_closedBall _ _
  have h1 := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => s^a * (s-1)^n)
    (f' := H') (C := E) (fun s hs => (hH s hs).2.2.hasDerivWithinAt) (fun s hs => (hH s hs).2.1)
    hν hθ
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (h.b_increment ht x θ ν) hE)
  have he : cutWeight Q ι a n (t,x) θ - cutWeight Q ι a n (t,x) ν =
      ι x * ((Q.phase.b (t,x) ν ^ a * (Q.phase.b (t,x) ν - 1)^n) *
        (tau Q.phase (t,x) θ - tau Q.phase (t,x) ν) +
      (Q.phase.b (t,x) θ ^ a * (Q.phase.b (t,x) θ - 1)^n -
        Q.phase.b (t,x) ν ^ a * (Q.phase.b (t,x) ν - 1)^n) * tau Q.phase (t,x) θ) := by
    rw [weight_eq,weight_eq]
    ring
  rw [he,abs_mul,abs_of_nonneg hι.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hι.2).trans ((abs_add_le _ _).trans ?_)
  refine add_le_add ?_ ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hH _ hν).1 (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

omit hH in
theorem weight_continuousOn (θ : Sphere) :
    ContinuousOn (fun q => cutWeight Q ι a n q θ) (Icc 0 S ×ˢ (univ : Set Space)) := by
  have hb : ContinuousOn (fun q => Q.phase.b q θ) (Icc 0 S ×ˢ (univ : Set Space)) :=
    smooth_continuousOn (joint_slab joint_b (mem_univ θ))
  have hτ : ContinuousOn (fun q => tau Q.phase q θ) (Icc 0 S ×ˢ (univ : Set Space)) :=
    smooth_continuousOn (joint_slab (joint_tau Q.phase) (mem_univ θ))
  exact (((h.ι_smooth.continuous.comp continuous_snd).continuousOn.mul (hb.rpow_const fun q hq =>
    Or.inl (Q.phase.b_pos hq.1 (mem_univ θ)).ne')).mul hτ).mul ((hb.sub continuousOn_const).pow n)

end CutInput
end Weights

/-- The `L²` norm of a function bounded by a multiple of a sum of three lengths. -/
theorem norm_three_le {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] {μ : Measure X}
    {f : X → V} {g₁ g₂ g₃ : X → ℝ} {M : ℝ} (h₁ : AEStronglyMeasurable g₁ μ)
    (h₂ : AEStronglyMeasurable g₂ μ) (h₃ : AEStronglyMeasurable g₃ μ)
    (h : ∀ x, ‖f x‖ ≤ M * (|g₁ x| + |g₂ x| + |g₃ x|)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal M * (eLpNorm g₁ 2 μ + eLpNorm g₂ 2 μ + eLpNorm g₃ 2 μ) := by
  have h4 : eLpNorm f 2 μ ≤ ENNReal.ofReal M *
      eLpNorm (fun x => ‖g₁ x‖ + ‖g₂ x‖ + ‖g₃ x‖) 2 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => (h x).trans_eq ?_) 2
    have h5 : 0 ≤ ‖g₁ x‖ + ‖g₂ x‖ + ‖g₃ x‖ := by positivity
    rw [Real.norm_of_nonneg h5]
    rfl
  refine h4.trans (mul_le_mul_right ?_ _)
  refine (eLpNorm_add_le (h₁.norm.add h₂.norm) h₃.norm one_le_two).trans ?_
  refine add_le_add ((eLpNorm_add_le h₁.norm h₂.norm one_le_two).trans ?_) (eLpNorm_norm g₃).le
  exact add_le_add (eLpNorm_norm g₁).le (eLpNorm_norm g₂).le

/-- Corollary `st:a19-angular-symbol:weights`. The constant depends only on `a`, `C₀`, `C_K`. For
every power `n`, with `e = ηκ₀^n`, the weight `F = ι b^a τ β^n` is bounded by `Ce`, its increments
on the own faces and sections of the angle ω are bounded by `Ceδ`, and its slice gradient and
angular differential on the own sections are bounded by `Ce` in `L²(dA_t)`. -/
theorem cut_weights (a C₀ CK : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {S : ℝ} (Q : OpticalSlab S Space)
    {Λ cF η : ℝ} {ι : Space → ℝ}, CutInput Q Λ ι C₀ CK cF η → ∀ n : ℕ,
    (∀ t ∈ Icc 0 S, ∀ x ν, |cutWeight Q ι a n (t,x) ν| ≤ C * (η*(1/64)^n)) ∧
    (∀ (ν θ : Sphere) (δ : ℝ), ‖θ.val - ν.val‖ ≤ δ → δ ≤ cF →
      Q.ownNorm 2 θ (fun q => ‖cutWeight Q ι a n q θ - cutWeight Q ι a n q ν‖ₑ) +
        Q.secNorm 2 θ (fun q => ‖cutWeight Q ι a n q θ - cutWeight Q ι a n q ν‖ₑ) ≤
          ENNReal.ofReal (C * (η*(1/64)^n) * δ)) ∧
    ∀ θ, ∀ t ∈ Icc 0 S, ∀ v,
      eLpNorm (fun x => Q.gradLength (fun q => cutWeight Q ι a n q θ) (t,x)) 2
          (sectionArea Q.phase t v θ) ≤ ENNReal.ofReal (C * (η*(1/64)^n)) ∧
        eLpNorm (fun x => angularD (cutWeight Q ι a n (t,x)) θ) 2 (sectionArea Q.phase t v θ) ≤
          ENNReal.ofReal (C * (η*(1/64)^n)) := by
  obtain ⟨K,hK,hf⟩ := factor_bounds a
  refine ⟨max 1 (8*K*C₀*CK^2),le_max_left _ _,fun {S} Q {Λ cF η ι} h n => ?_⟩
  obtain ⟨H',hH⟩ := hf n
  obtain ⟨κ,hκ⟩ : ∃ κ : ℝ, κ = (1/64)^n := ⟨_,rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  rw [← hκ] at hH ⊢
  have hE : 0 ≤ K * κ := by positivity
  have h1 := h.one_le_C₀
  have h2 := h.one_le_CK
  have hη := h.η_mem.1
  have hCK : 1 ≤ CK^2 := one_le_pow₀ h2
  have hC : 8*K*C₀*CK^2 ≤ max 1 (8*K*C₀*CK^2) := le_max_right _ _
  have hM : 0 ≤ K*κ*C₀*CK := by positivity
  have hτ (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) :
      AEStronglyMeasurable (fun x => tau Q.phase (t,x) θ) (sectionArea Q.phase t v θ) :=
    (PositivePhase.slice_smooth (joint_slab (joint_tau Q.phase) (mem_univ θ))
      ht).continuous.aestronglyMeasurable
  refine ⟨fun t ht x ν => ?_,fun ν θ δ hd hδ => ?_,fun θ t ht v => ⟨?_,?_⟩⟩
  · refine (h.weight_le hH ht x ν).trans ?_
    calc K*κ*(C₀*η) = K*C₀*1*(η*κ) := by ring
      _ ≤ 8*K*C₀*CK^2*(η*κ) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  · have hs : Q.secNorm 2 θ (fun q => ‖cutWeight Q ι a n q θ - cutWeight Q ι a n q ν‖ₑ) ≤
        ENNReal.ofReal (4*K*C₀*CK^2*(η*κ)*δ) := by
      refine OpticalSlab.secNorm_le fun t ht v => ?_
      obtain ⟨d,hd'⟩ : ∃ d, d = ‖θ.val - ν.val‖ := ⟨_,rfl⟩
      have hd0 : 0 ≤ d := hd' ▸ norm_nonneg _
      have hν : Continuous fun x => tau Q.phase (t,x) ν :=
        (PositivePhase.slice_smooth (joint_slab (joint_tau Q.phase) (mem_univ ν)) ht).continuous
      have k1 := norm_three_le (μ := sectionArea Q.phase t v θ)
        (f := fun x => cutWeight Q ι a n (t,x) θ - cutWeight Q ι a n (t,x) ν)
        (g₁ := fun x => tau Q.phase (t,x) θ - tau Q.phase (t,x) ν)
        (g₂ := fun x => d * tau Q.phase (t,x) θ) (g₃ := fun _ => 0) (M := 2*(K*κ*C₀*CK))
        ((hτ θ ht v).sub hν.aestronglyMeasurable) ((hτ θ ht v).const_mul d)
        aestronglyMeasurable_const fun x => by
          refine (h.weight_increment hH ht x θ ν).trans ?_
          rw [← hd',abs_zero,add_zero,abs_mul,abs_of_nonneg hd0]
          obtain ⟨A,hA⟩ : ∃ A, A = |tau Q.phase (t,x) θ - tau Q.phase (t,x) ν| := ⟨_,rfl⟩
          obtain ⟨B,hB⟩ : ∃ B, B = |tau Q.phase (t,x) θ| := ⟨_,rfl⟩
          have hA0 : 0 ≤ A := hA ▸ abs_nonneg _
          have hB0 : 0 ≤ B := hB ▸ abs_nonneg _
          rw [← hA,← hB]
          have m1 : K*κ*A ≤ 2*(K*κ*C₀*CK)*A := by
            refine mul_le_mul_of_nonneg_right ?_ hA0
            have := one_le_mul_of_one_le_of_one_le h1 h2
            nlinarith [mul_le_mul_of_nonneg_left this hE]
          have m2 : K*κ*(C₀*(π/2*d))*B ≤ 2*(K*κ*C₀*CK)*(d*B) := by
            have hp : π/2 ≤ 2*CK := by linarith [Real.pi_le_four]
            have h0 : 0 ≤ K*κ*C₀*(d*B) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hp h0]
          linarith
      have k2 : eLpNorm (fun x => d * tau Q.phase (t,x) θ) 2 (sectionArea Q.phase t v θ) ≤
          ENNReal.ofReal (d * (CK*η)) := by
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => tau Q.phase (t,x) θ) (c := d)
          (.of_forall fun x => ?_) 2).trans ?_
        · rw [norm_mul,Real.norm_of_nonneg hd0]
        · rw [ENNReal.ofReal_mul hd0]
          exact mul_le_mul_right ((le_self_add.trans (le_self_add.trans le_self_add)).trans
            (h.section_le θ t ht v)) _
      have k3 := h.increment_le θ ν (hd.trans hδ) t ht v
      rw [← hd'] at k3 hd
      rw [eLpNorm_enorm]
      refine k1.trans ((mul_le_mul_right (add_le_add (add_le_add k3 k2)
        (eLpNorm_zero' (μ := sectionArea Q.phase t v θ) (p := 2)).le) _).trans ?_)
      rw [add_zero,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 2*(K*κ*C₀*CK)*(CK*η*d + d*(CK*η)) = 4*K*C₀*CK^2*(η*κ)*d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
    have ho := OpticalSlab.ownNorm_le_secNorm (Q := Q) (p := 2) (θ := θ)
      (F := fun q => ‖cutWeight Q ι a n q θ - cutWeight Q ι a n q ν‖ₑ) h.S_le two_ne_zero
      ENNReal.ofNat_ne_top (continuousOn_iff_continuous_restrict.mp
        ((h.weight_continuousOn θ).sub (h.weight_continuousOn ν)).enorm).measurable
    refine (add_le_add (ho.trans hs) hs).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = 8*K*C₀*CK^2*(η*κ)*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hδ0
  · refine (norm_three_le (M := K*κ*C₀*CK) (hτ θ ht v)
      (g₂ := fun x => Q.gradLength (fun q => tau Q.phase q θ) (t,x))
      (g₃ := fun x => Q.gradLength (fun q => Q.phase.b q θ) (t,x))
      (gradLength_continuous (joint_slab (joint_tau Q.phase) (mem_univ θ)) ht).aestronglyMeasurable
      (gradLength_continuous (joint_slab joint_b (mem_univ θ)) ht).aestronglyMeasurable
      fun x => ?_).trans ?_
    · have h0 (f : ℝ × Space → ℝ) : 0 ≤ Q.gradLength f (t,x) := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg (h0 _),abs_of_nonneg (h0 _),abs_of_nonneg (h0 _)]
      exact h.weight_grad hH ht x θ
    · refine (mul_le_mul_right (le_trans ?_ (h.section_le θ t ht v)) _).trans ?_
      · exact add_le_add (le_self_add) le_rfl
      · rw [← ENNReal.ofReal_mul hM]
        refine ENNReal.ofReal_le_ofReal ?_
        calc K*κ*C₀*CK*(CK*η) = 1*(K*C₀*CK^2*(η*κ)) := by ring
          _ ≤ 8*(K*C₀*CK^2*(η*κ)) := by gcongr; norm_num
          _ = 8*K*C₀*CK^2*(η*κ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  · refine (norm_three_le (M := K*κ*C₀*CK) (hτ θ ht v)
      (g₂ := fun x => ‖angularD (tau Q.phase (t,x)) θ‖)
      (g₃ := fun _ => 0) (angularD_continuous (joint_tau Q.phase) ht θ).norm.aestronglyMeasurable
      aestronglyMeasurable_const fun x => ?_).trans ?_
    · rw [abs_norm,abs_zero,add_zero]
      exact h.weight_angular hH ht x θ
    · refine (mul_le_mul_right (add_le_add (add_le_add le_rfl (eLpNorm_norm _).le)
        (eLpNorm_zero' (μ := sectionArea Q.phase t v θ) (p := 2)).le) _).trans ?_
      rw [add_zero]
      refine (mul_le_mul_right (le_trans ?_ (h.section_le θ t ht v)) _).trans ?_
      · exact (add_le_add le_self_add le_rfl).trans le_self_add
      · rw [← ENNReal.ofReal_mul hM]
        refine ENNReal.ofReal_le_ofReal ?_
        calc K*κ*C₀*CK*(CK*η) = 1*(K*C₀*CK^2*(η*κ)) := by ring
          _ ≤ 8*(K*C₀*CK^2*(η*κ)) := by gcongr; norm_num
          _ = 8*K*C₀*CK^2*(η*κ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

end Curvature.Optical.PhaseSlab
