import Curvature.Optical.Buffer.Angular.ExteriorShear
import Curvature.Optical.Buffer.Angular.NormalGradient
import Curvature.Optical.Buffer.Angular.OwnBounds
import Curvature.Optical.Buffer.Angular.RayCoefficients
import Curvature.Optical.Buffer.Angular.SymbolArrays

/-!
# Physical bounds of an angular prefix

Step 1 of `st:a19-angular-symbol:global`. The ordinary lengths, the normal and shear derivatives and
the exterior shear are collected with one constant which depends on the fixed preparation only. The
tensors have their observer lengths, which on screen and slice tensors are the induced ones.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form)
open Dispersive (angularD)
open Metric (closedBall)
open PhaseSlab (amplitude covE face length₁ length₂ normalH planeBasis roundH sectionArea)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere} {ℓ : ℝ × Space → ℝ} {c : ℝ}

/-- The form `(X,Y) ↦ g(∇_XN_ω,Y)`, extended by zero on T. -/
def normalForm (θ : Sphere) (p : ℝ × Space) : Form (ℝ × Space) :=
  (B.slab.slice p).bilinearComp ((covE B.slab p fun q => B.N q θ).comp
    ((ContinuousLinearMap.inr ℝ ℝ Space).comp (.snd ℝ ℝ Space))) (.snd ℝ ℝ Space)

variable {B}

/-- The observer length of `∇N_ω` as a map is the length of the form. -/
theorem normalForm_size {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    PhaseSlab.size B.slab p (two (B.normalForm θ p)) = ordinaryLength B.phase θ .gradN p := by
  refine congrArg (fun A : Form (ℝ × Space) => PhaseSlab.size B.slab p (two A)) ?_
  refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
  change _ = PhaseSlab.observer B.slab p ((0:ℝ),covE B.slab p (fun q => B.N q θ) ((0:ℝ),X.2)) Y
  rw [PhaseSlab.observer_apply,PhaseSlab.T_pair B.slab hp,PhaseSlab.metric_slice]
  simp only [mul_zero,neg_zero,zero_mul,zero_add,add_zero]
  rfl

theorem eLpNorm_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : ∀ x, 0 ≤ f x) : eLpNorm (fun x => ENNReal.ofReal (f x)) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_congr_enorm_ae (.of_forall fun x => by
    rw [enorm_eq_self,Real.enorm_of_nonneg (h x)])

/-- Sections bounds from the ordinary lengths of the faces. -/
theorem SliceBound.of_ordinary {m : OrdinaryLength} (hO : ∀ f : Face, ∀ t ∈ Icc 0 S,
    f.sectionPower B 2 (f.ordinary B m) t ≤ ENNReal.ofReal c)
    (hℓ : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |ℓ p| ≤ ordinaryLength B.phase θ m p) :
    B.SliceBound θ ℓ c := fun t ht v => by
  refine le_trans (eLpNorm_mono_enorm fun x => ?_) (hO ⟨v,θ,planeBasis θ⟩ t ht)
  rw [enorm_eq_self,Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hℓ (t,x) ht)

theorem SliceBound.of_sec (h0 : ∀ p, 0 ≤ ℓ p) (h : B.secNorm 2 θ
    ((Icc 0 S ×ˢ (univ : Set Space)).indicator fun q => ENNReal.ofReal (ℓ q)) ≤
      ENNReal.ofReal c) : B.SliceBound θ ℓ c := fun t ht v => by
  refine le_trans (le_of_eq ?_) ((PhaseSlab.OpticalSlab.section_le_secNorm
    (Q := B.toOpticalSlab) ht v).trans h)
  rw [← eLpNorm_ofReal fun x => h0 (t,x)]
  refine congrArg (fun g : Space → ℝ≥0∞ => eLpNorm g 2 _) (funext fun x => ?_)
  exact (indicator_of_mem (s := Icc (0:ℝ) S ×ˢ (univ : Set Space)) (a := (t,x))
    ⟨ht,mem_univ x⟩ fun q => ENNReal.ofReal (ℓ q)).symm

theorem FaceBound.of_own (h0 : ∀ p, 0 ≤ ℓ p) (h : B.ownNorm 2 θ
    ((Icc 0 S ×ˢ (univ : Set Space)).indicator fun q => ENNReal.ofReal (ℓ q)) ≤
      ENNReal.ofReal c) : B.FaceBound θ ℓ c := fun v => by
  refine le_trans (le_of_eq ?_) ((le_iSup (fun v => eLpNorm ((Icc 0 S ×ˢ
    (univ : Set Space)).indicator fun q => ENNReal.ofReal (ℓ q)) 2 (face B.phase v θ)) v).trans h)
  rw [← eLpNorm_ofReal h0]
  refine eLpNorm_congr_ae ?_
  filter_upwards [face_slab v θ] with q hq using
    (indicator_of_mem (s := Icc (0:ℝ) S ×ˢ (univ : Set Space)) hq
      fun q => ENNReal.ofReal (ℓ q)).symm

end BufferSlab

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The physical bounds of a prepared buffer with one constant `K`. The section norms run over all
times and levels, the face norms over all levels, both at the angle of the field. -/
structure PreparedBuffer.PhysicalBounds {P : Preparation p₀} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  η_mem : η ∈ Ioc (0:ℝ) 1
  chart_le : h ≤ K*η
  tau_sup : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, |PhaseSlab.tau D.phase p θ| ≤ K*η
  tau_own : ∀ θ, D.SliceBound θ (fun p => PhaseSlab.tau D.phase p θ) (K*η)
  tau_grad : ∀ θ, D.SliceBound θ (fun p => D.slab.length p
    (D.slab.grad p fun q => PhaseSlab.tau D.phase q θ)) (K*η)
  tau_turn : ∀ θ, D.SliceBound θ (fun p => ‖angularD (PhaseSlab.tau D.phase p) θ‖) (K*η)
  shear_own : ∀ θ, D.SliceBound θ (fun p =>
    PhaseSlab.size D.slab p (two (D.phase.jet p θ).chi)) (K*η)
  second_own : ∀ θ, D.SliceBound θ (fun p =>
    PhaseSlab.size D.slab p (two (secondForm D.slab p))) (K*η)
  accel : ∀ θ, D.SliceBound θ (fun p => D.slab.length p
    (D.slab.grad p fun q => Real.log (D.slab.n q))) (K*η)
  b_grad : ∀ θ, D.SliceBound θ (fun p => D.slab.length p
    (D.slab.grad p fun q => D.b q θ)) (K*η)
  normal_grad : ∀ θ, D.SliceBound θ (fun p =>
    PhaseSlab.size D.slab p (two (D.normalForm θ p))) (K*η)
  amplitude_diff : ∀ θ, D.FaceBound θ (fun p => PhaseSlab.size D.slab p (one
    (diff (Time.Domain.closedInterval D.pos) (fun q => amplitude D.phase q θ) p))) (K*η)
  /-- The derivatives of the arrays of `J` and `χ`. -/
  slot_grad : ∀ θ, D.SliceBound θ (D.slopeJ D.frame θ) (K*η)
  slot_turn : ∀ θ, D.SliceBound θ
    ((Icc 0 S ×ˢ closedBall 0 (radiusTwo 2 P.par.Λ P.R)).indicator (D.turnJ θ)) (K*η)
  shear_grad : ∀ θ, D.FaceBound θ (D.slopeChi D.frame θ) (K*η)
  shear_turn : ∀ θ, D.FaceBound θ (D.turnShear θ) (K*η)
  turn_section : ∀ θ, D.SliceBound θ (D.turnShear θ) (K*η)
  /-- The exterior increments of the null second form. -/
  exterior_section : ∀ θ ν : Sphere, D.SliceBound θ (fun q => (1 - P.ι q.2) *
    PhaseSlab.size D.slab q (two ((D.phase.jet q θ).chi - (D.phase.jet q ν).chi)))
      (K*η*‖(θ:Space) - ν‖)
  exterior_face : ∀ θ ν : Sphere, D.FaceBound θ (fun q => (1 - P.ι q.2) *
    PhaseSlab.size D.slab q (two ((D.phase.jet q θ).chi - (D.phase.jet q ν).chi)))
      (K*η*‖(θ:Space) - ν‖)
  /-- The second angular derivatives of the normal and of `b⁻¹` off the inner region. -/
  outside : ∀ t ∈ Icc 0 S, ∀ x : Space, 2*P.R < ‖x‖ → ∀ θ : Sphere,
    length₂ (D.slab.slice (t,x)) (normalH D.phase (t,x) θ) +
      length₂ (.mul ℝ ℝ) (roundH (fun ν => (D.b (t,x) ν)⁻¹) θ) +
      length₁ (.mul ℝ ℝ) (angularD (fun ν => (D.b (t,x) ν)⁻¹) θ) ≤ K
  /-- The four coefficients on the integral curves of `nL` in the optical charts. -/
  rays : ∀ (f : Face) (i : Fin 4) (y : EuclideanSpace ℝ (Fin 2)), timeSquare S
    (f.rayFields D.toBufferSlab i ∘ f.chart D.toBufferSlab) y ≤ ENNReal.ofReal (K*η)

/-- The common constant is chosen from the preparation before the prefix. -/
theorem AngularPrefix.physical_bounds (P : AngularChoices p₀) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {S h η : ℝ} (D : AngularPrefix P S h η), D.buffer.PhysicalBounds K := by
  obtain ⟨C₁,hC₁,h₁⟩ := AngularPrefix.ordinary_derivatives
  obtain ⟨C₂,hC₂,h₂⟩ := AngularPrefix.shear_derivatives
  obtain ⟨C₃,hC₃,h₃⟩ := AngularPrefix.normal_derivatives P
  obtain ⟨M,hM,h₄⟩ := PreparedBuffer.exterior_shear P.toPreparation
  obtain ⟨C₅,Cg,Cu,hC₅,-,-,h₅⟩ := PreparedBuffer.exterior_input P.toPreparation
  set c₁ := C₁ P.Kb P.par.Λ
  set c₂ := C₂ P.Kb P.par.Λ
  set c₄ := 16 * π * √P.par.Λ * (P.par.K + √2) * M with hc₄
  have k₁ : 0 ≤ c₁ := hC₁ _ _
  have k₂ : 0 < c₂ := hC₂ _ _
  have k₄ : 0 ≤ |c₄| := abs_nonneg _
  have kb : 1 ≤ P.Kb := P.one_le_Kb
  refine ⟨P.Kb + c₁ + 2*c₂ + C₃ + |c₄| + C₅,by linarith,fun {S h η} D => ?_⟩
  set K := P.Kb + c₁ + 2*c₂ + C₃ + |c₄| + C₅ with hK
  have hη : 0 < η := D.size.1
  have e₁ : c₁*η ≤ K*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
  have e₂ : c₂*η ≤ K*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
  have e₃ : C₃*η ≤ K*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
  have hO (f : Face) := (h₁ D f).1
  have hf (i : Fin 10) (f : Face) (t : ℝ) (ht : t ∈ Icc 0 S) :
      f.sectionPower D.buffer.toBufferSlab 2 (f.ordinary D.buffer.toBufferSlab (fieldList i)) t ≤
        ENNReal.ofReal (K*η) := ((parts_le (Face.field_le_sum i ht)).1.trans (hO f)).trans
          (ENNReal.ofReal_le_ofReal e₁)
  have hd (i : Fin 7) (f : Face) (t : ℝ) (ht : t ∈ Icc 0 S) : f.sectionPower
      D.buffer.toBufferSlab 2 (f.ordinary D.buffer.toBufferSlab (derivativeList i)) t ≤
        ENNReal.ofReal (K*η) := ((Face.derivative_le_sum i ht).trans (hO f)).trans
          (ENNReal.ofReal_le_ofReal e₁)
  have hs (θ : Sphere) := parts_le (h₂ D θ)
  have hs' (θ : Sphere) := parts_le (hs θ).2
  have hn (θ : Sphere) := parts_le (h₃ D θ).2
  have hx (θ ν : Sphere) : 16 * π * √P.par.Λ * (P.par.K + √2) * M * η * ‖(θ:Space) - ν‖ ≤
      K*η*‖(θ:Space) - ν‖ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hη.le) (norm_nonneg _)
    linarith [le_abs_self c₄]
  have hx' (θ ν : Sphere) := parts_le (((h₄ D.buffer).2 θ ν).trans
    (ENNReal.ofReal_le_ofReal (hx θ ν)))
  have hι (q : ℝ × Space) (θ ν : Sphere) : 0 ≤ (1 - P.ι q.2) * PhaseSlab.size D.buffer.slab q
      (two ((D.buffer.phase.jet q θ).chi - (D.buffer.phase.jet q ν).chi)) :=
    mul_nonneg (sub_nonneg.mpr (P.ι_spec.2.1 q.2).2) (PhaseSlab.size_nonneg _ _)
  have ht (θ : Sphere) : D.buffer.SliceBound θ (D.buffer.turnShear θ) (c₂*η) :=
    .of_sec (fun _ => Real.sqrt_nonneg _) (hs' θ).2
  exact
  { one_le := by linarith
    η_mem := D.size
    chart_le := D.chart_size.2.trans (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    tau_sup := fun p hp θ => by
      have h5 := (Face.sup_le_sum (f := ⟨D.buffer.u (p.1,p.2,θ),θ,planeBasis θ⟩)
        (B := D.buffer.toBufferSlab) (p := p) ⟨hp,rfl⟩).1.trans (hO _)
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h5).trans e₁
    tau_own := fun θ => .of_ordinary (hf 9) fun p _ => le_rfl
    tau_grad := fun θ => .of_ordinary (hd 4) fun p _ => (abs_of_nonneg (Real.sqrt_nonneg _)).le
    tau_turn := fun θ => by
      refine ((ht θ).smul (Real.sqrt_nonneg 3)).mono (fun p hp => ?_) ?_
      · have h5 := D.buffer.tau_turn_le D.buffer.frame hp θ
        rw [abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
        exact h5.trans (le_abs_self _)
      · have h6 : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        nlinarith [mul_pos k₂ hη]
    shear_own := fun θ => .of_ordinary (hf 0) fun p hp => by
      rw [abs_of_nonneg (PhaseSlab.size_nonneg _ _)]
      have hl := D.buffer.phase.laws (p := p) hp (mem_univ θ)
      exact (FixedFace.size_two_screen hp (mem_univ θ) hl.chi_proj_left hl.chi_proj_right).le
    second_own := fun θ => .of_ordinary (hd 5) fun p _ =>
      (abs_of_nonneg (PhaseSlab.size_nonneg _ _)).le
    accel := fun θ => .of_ordinary (hd 6) fun p _ => (abs_of_nonneg (Real.sqrt_nonneg _)).le
    b_grad := fun θ => .of_ordinary (hd 3) fun p _ => (abs_of_nonneg (Real.sqrt_nonneg _)).le
    normal_grad := fun θ => .of_ordinary (hf 8) fun p hp => by
      rw [abs_of_nonneg (PhaseSlab.size_nonneg _ _),BufferSlab.normalForm_size hp]
      rfl
    amplitude_diff := fun θ v => by
      have h5 := (parts_le (Face.bulk_le_sum (f := ⟨v,θ,planeBasis θ⟩)
        (B := D.buffer.toBufferSlab)).2.2).2.trans (hO _)
      refine le_trans (le_of_eq ?_) (h5.trans (ENNReal.ofReal_le_ofReal e₁))
      exact (BufferSlab.eLpNorm_ofReal fun q => PhaseSlab.size_nonneg _ _).symm
    slot_grad := fun θ => (BufferSlab.SliceBound.of_sec (fun _ => Real.sqrt_nonneg _)
      (parts_le (hn θ).1).2).mono (fun _ _ => le_rfl) e₃
    slot_turn := fun θ t ht v => by
      refine le_trans (eLpNorm_mono_enorm fun x => ?_) (((PhaseSlab.OpticalSlab.section_le_secNorm
        (Q := D.buffer.toOpticalSlab) ht v).trans (parts_le (hn θ).2).2).trans
          (ENNReal.ofReal_le_ofReal e₃))
      by_cases hx : (t,x) ∈ Icc 0 S ×ˢ closedBall (0:Space) (radiusTwo 2 P.par.Λ P.R)
      · rw [indicator_of_mem hx,indicator_of_mem (show (t,x) ∈ D.outerCompact from hx),
          enorm_eq_self]
        exact (Real.enorm_of_nonneg (Real.sqrt_nonneg _)).le
      · rw [indicator_of_notMem hx,enorm_zero]
        exact zero_le
    shear_grad := fun θ v => by
      refine le_trans (le_of_eq ?_) (((le_iSup (fun v => eLpNorm (fun q => ENNReal.ofReal
        (D.buffer.slopeChi D.buffer.frame θ q)) 2 (face D.buffer.phase v θ)) v).trans
          (hs θ).1).trans (ENNReal.ofReal_le_ofReal e₂))
      exact (BufferSlab.eLpNorm_ofReal fun q => Real.sqrt_nonneg _).symm
    shear_turn := fun θ => (BufferSlab.FaceBound.of_own (fun _ => Real.sqrt_nonneg _)
      (hs' θ).1).mono (fun _ _ => le_rfl) e₂
    turn_section := fun θ => (ht θ).mono (fun _ _ => le_rfl) e₂
    exterior_section := fun θ ν => .of_sec (fun q => hι q θ ν) (hx' θ ν).2
    exterior_face := fun θ ν => .of_own (fun q => hι q θ ν) (hx' θ ν).1
    outside := fun t ht x hx θ => by
      have hR := P.R_bounds
      obtain ⟨j,-,hj⟩ := Exterior.LapseSize.dyadic_cover (j₀ := 0) (x := x)
        (by rw [Exterior.radius,pow_zero]; linarith)
      refine ((h₅ D.buffer).normal_le j ?_ t ht x hj θ).trans (by linarith)
      linarith [hj.2]
    rays := fun f i y => ((D.ray_coefficients f).2.2 i y).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hη.le)) }

end Curvature.Optical.Buffer
