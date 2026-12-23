import Curvature.Aggregation.GeometricRows.PairField

/-!
# The fields of the coefficient rows

For Lemma `st:fd144-1:compact-adjoint`. All factors of the rows of `𝕮` are jointly continuous in the
point of the closed slab and in the two angles where `h > 0`. The slopes and the scalars are pair
fields. The second fundamental forms, the accelerations and the divergence of `h⁻¹U` are expressed
by `χ`, `k`, `ζ` and the lapse, and the covariant derivatives of `χ'` and `Ξ'` by the derivatives of
`Z` and `z`.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open Dispersive.Rays (joint_chi joint_const joint_eval joint_N joint_zeta)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (Theta Twist U V Xi Z acceleration alpha chi divU domain endo formTrace
  k₁ logGrad raise sigma sinSq sliceDiv zeta)
open Optical.NormalData (Event)
open Optical.PhaseSlab (projN slice_invertible tau)
open OrientedGram (joint_value)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-! ### Pair fields -/

section Smooth

variable (P : SpherePhase D)

/-- A family of bilinear forms is jointly smooth if its values on fixed vectors are. -/
theorem joint_form {B : Event → Sphere → Space →L[ℝ] Space →L[ℝ] ℝ}
    (h : ∀ v w, P.JointFunction fun q θ => B q θ v w) : P.JointFunction B := fun χ hχ ψ hψ =>
  contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => h v w χ hχ ψ hψ

theorem joint_covector {a : Event → Sphere → Space →L[ℝ] ℝ}
    (h : ∀ v, P.JointFunction fun q θ => a q θ v) : P.JointFunction a := fun χ hχ ψ hψ =>
  contDiffOn_clm_apply.mpr fun v => h v χ hχ ψ hψ

theorem joint_normal : P.JointFunction fun q θ => ((0:ℝ),PhaseSlab.normal P q θ) :=
  joint_value joint_N

variable {P} in
/-- The values of `k` on jointly smooth vector fields. -/
theorem joint_k {X Y : Event → Sphere → ℝ × Space} (hX : P.JointVector X) (hY : P.JointVector Y) :
    P.JointFunction fun q θ => (P.jet q θ).k (X q θ) (Y q θ) :=
  .of fun ψ hψ => ⟨fun χ hχ q => ((P.optics hχ hψ).jet q).k
    (PositivePhase.vectorIn χ ψ X q) (PositivePhase.vectorIn χ ψ Y q),fun θ hθ =>
    ⟨fun χ hχ => LocalOptics.smooth_k.apply₂ (hX χ hχ ψ hψ) (hY χ hχ ψ hψ),
      fun χ hχ p hp hx => by
        rw [(P.jet_chart hχ hψ hp hx hθ).k,(hX.comp hψ hθ).value χ hχ p hp hx,
          (hY.comp hψ hθ).value χ hχ p hp hx]⟩⟩

theorem joint_chiForm : P.JointFunction (chi P) := joint_form P fun v w =>
  joint_eval joint_chi (Y := ![fun _ _ => ((0:ℝ),v),fun _ _ => ((0:ℝ),w)]) fun i => by
    fin_cases i
    · exact joint_const v
    · exact joint_const w

theorem joint_one {T : Event → Sphere → (ℝ × Space) →L[ℝ] ℝ}
    (hT : P.JointTensor fun q θ => one (T q θ)) :
    P.JointFunction fun q θ => (T q θ).comp (.inr ℝ ℝ Space) :=
  joint_covector P fun v => joint_eval hT (Y := fun _ _ _ => ((0:ℝ),v)) fun _ => joint_const v

theorem joint_zetaForm : P.JointFunction (zeta P) := joint_one P joint_zeta

theorem joint_kappa : P.JointFunction fun q θ => (P.jet q θ).kappa.comp (.inr ℝ ℝ Space) :=
  joint_one P (.of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_kappa hψ hθ⟩)

theorem field_slice : PairField J fun q _ _ => D.slice q :=
  .outer fun _ hq => D.slice_smoothWithin hq.1

include P in
theorem field_k : PairField J fun q _ _ => D.k q :=
  .left (P := P) (f := fun q _ => D.k q) (joint_form P fun v w =>
    joint_k (joint_const v) (joint_const w))

theorem field_N : PairField J fun q θ _ => PhaseSlab.normal P q θ :=
  (PairField.left (joint_normal P)).linear (.snd ℝ ℝ Space)

theorem field_N' : PairField J fun q _ θ' => PhaseSlab.normal P q θ' :=
  (PairField.right (joint_normal P)).linear (.snd ℝ ℝ Space)

theorem field_s : PairField J (Canonical.s P) := (field_slice.eval (field_N P)).eval (field_N' P)

theorem field_q : PairField J (Canonical.q P) := (field_s P).sub (.outer contDiffOn_const)

theorem field_sinSq : PairField J (sinSq P) :=
  ((PairField.outer (contDiffOn_const (c := (1:ℝ)))).sub ((field_s P).smul (field_s P))).congr
    fun q _ θ θ' => by rw [sinSq,pow_two,smul_eq_mul]

theorem field_U : PairField J (U P) := (field_N P).sub ((field_s P).smul (field_N' P))

theorem field_V : PairField J (V P) := (field_N' P).sub ((field_s P).smul (field_N P))

theorem field_tau : PairField J fun q θ _ => tau P q θ := .left (PhaseSlab.joint_tau P)

theorem field_chi' : PairField J fun q _ θ' => chi P q θ' := .right (joint_chiForm P)

theorem field_Xi' : PairField J fun q _ θ' => Xi P q θ' := by
  have h : PairField J fun q _ θ' => (1/2:ℝ) • (zeta P q θ' +
      (P.jet q θ').kappa.comp (.inr ℝ ℝ Space)) :=
    .right (f := fun q θ' => (1/2:ℝ) • (zeta P q θ' + (P.jet q θ').kappa.comp (.inr ℝ ℝ Space)))
      fun χ hχ ψ hψ => ((joint_zetaForm P χ hχ ψ hψ).add (joint_kappa P χ hχ ψ hψ)).const_smul _
  exact h.congr fun q hq _ θ' => ContinuousLinearMap.ext fun Y =>
    Canonical.Xi_eq P hq.1 (mem_univ θ') Y

theorem field_K' : PairField J fun q _ θ' => Canonical.K P q θ' :=
  ((field_k P).eval (field_N' P)).eval (field_N' P)

theorem field_Z : PairField J (Z P) := ((field_chi' P).eval (field_U P)).eval (field_U P)

theorem field_z : PairField J (Canonical.z P) := (field_Xi' P).eval (field_U P)

end Smooth

/-! ### Continuity -/

section Continuity

variable (P : SpherePhase D) {A : Set (Event × (Sphere × Sphere))}
    (hA : A ⊆ side J.carrier Space ×ˢ univ)
include hA

/-- The vector represented by a covector is jointly continuous. -/
theorem raise_continuous {a : Event × (Sphere × Sphere) → Space →L[ℝ] ℝ}
    (ha : ContinuousOn a A) : ContinuousOn (fun w => raise D w.1 (a w)) A := by
  have h : ContinuousOn (fun w : Event × (Sphere × Sphere) => (D.slice w.1).inverse) A := by
    intro w hw
    have h₁ : ContinuousWithinAt (fun w : Event × (Sphere × Sphere) => D.slice w.1) A w :=
      (field_slice (D := D)).value.mono hA w hw
    exact ContinuousAt.comp_continuousWithinAt (f := fun w : Event × (Sphere × Sphere) =>
      D.slice w.1) ((slice_invertible (D := D) (hA hw).1.1).contDiffAt_map_inverse
        (n := 0)).continuousAt h₁
  exact h.clm_apply ha

theorem endo_continuous {B : Event × (Sphere × Sphere) → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hB : ContinuousOn B A) : ContinuousOn (fun w => endo D w.1 (B w)) A :=
  continuousOn_clm_apply.mpr fun _ => raise_continuous hA (hB.clm_apply continuousOn_const)

theorem trace_continuous {B : Event × (Sphere × Sphere) → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hB : ContinuousOn B A) : ContinuousOn (fun w => formTrace D w.1 (B w)) A := by
  let L : (Space →L[ℝ] Space) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ Space) ∘ₗ ContinuousLinearMap.coeLM ℝ
  exact L.continuous_of_finiteDimensional.comp_continuousOn (endo_continuous hA hB)

/-- The projection along a jointly continuous normal. -/
theorem proj_continuous {N X : Event × (Sphere × Sphere) → Space} (hN : ContinuousOn N A)
    (hX : ContinuousOn X A) :
    ContinuousOn (fun w => X w - D.slice w.1 (X w) (N w) • N w) A :=
  hX.sub ((((field_slice.value.mono hA).clm_apply hX).clm_apply hN).smul hN)

/-- `⟨𝔞,X⟩` for the gradient `𝔞` of the logarithm of the lapse. -/
theorem slope_continuous {X : Event × (Sphere × Sphere) → Space} (hX : ContinuousOn X A) :
    ContinuousOn (fun w => D.slice w.1 (logGrad D w.1) (X w)) A := by
  have h : PairField J fun q (_ _ : Sphere) => Real.log (D.n q) :=
    .outer fun q hq => (D.lapse_smoothWithin hq.1).log (D.positive q.1 hq.1 q.2).ne'
  exact (h.along hA (continuousOn_const.prodMk hX)).congr fun w hw =>
    Canonical.logGrad_pair (hA hw).1.1 _

/-! ### The coefficients of one angle

`N`, `χ` and `ζ` are given at jointly continuous angles. -/

variable {α : Event × (Sphere × Sphere) → Sphere}
    (cN : ContinuousOn (fun w => PhaseSlab.normal P w.1 (α w)) A)
include cN

theorem projN_continuous {X : Event × (Sphere × Sphere) → Space} (hX : ContinuousOn X A) :
    ContinuousOn (fun w => projN P w.1 (α w) (X w)) A := proj_continuous hA cN hX

/-- `α = (k₁-ζ)^♯`. -/
theorem alpha_continuous (cζ : ContinuousOn (fun w => zeta P w.1 (α w)) A) :
    ContinuousOn (fun w => alpha P w.1 (α w)) A := by
  have h₁ : ContinuousOn (fun w => k₁ P w.1 (α w)) A := continuousOn_clm_apply.mpr fun v =>
    ((((field_k P).value.mono hA).clm_apply cN).clm_apply
      (projN_continuous P hA cN continuousOn_const))
  exact (raise_continuous hA (h₁.sub cζ)).congr fun w hw =>
    Canonical.raise_unique (D := D) (hA hw).1.1 fun Y => Canonical.alpha_pair P _ (hA hw).1.1 Y

/-- `Θ = χ+ΠkΠ`. -/
theorem theta_continuous (cχ : ContinuousOn (fun w => chi P w.1 (α w)) A) :
    ContinuousOn (fun w => Theta P w.1 (α w)) A := by
  refine continuousOn_clm_apply.mpr fun v => continuousOn_clm_apply.mpr fun v' => ?_
  refine ContinuousOn.congr ?_ fun w hw =>
    (Canonical.normal_derivatives P (hA hw).1.1 (mem_univ (α w))).2.2.2.1 v v'
  exact ((cχ.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((((field_k P).value.mono hA).clm_apply (projN_continuous P hA cN continuousOn_const)).clm_apply
      (projN_continuous P hA cN continuousOn_const))

end Continuity

/-! ### The two angles -/

section Pair

variable (P : SpherePhase D) {A : Set (Event × (Sphere × Sphere))}
    (hA : A ⊆ side J.carrier Space ×ˢ univ)
include hA

/-- `Θ`, `Θ'`, `α` and `α'`. -/
theorem angles_continuous : ContinuousOn (fun w => Theta P w.1 w.2.1) A ∧
    ContinuousOn (fun w => Theta P w.1 w.2.2) A ∧ ContinuousOn (fun w => alpha P w.1 w.2.1) A ∧
    ContinuousOn (fun w => alpha P w.1 w.2.2) A := by
  have c₁ := (PairField.left (joint_chiForm P)).value.mono hA
  have c₂ := (field_chi' P).value.mono hA
  have c₃ := (PairField.left (joint_zetaForm P)).value.mono hA
  have c₄ := (PairField.right (joint_zetaForm P)).value.mono hA
  have n₁ := (field_N P).value.mono hA
  have n₂ := (field_N' P).value.mono hA
  exact ⟨theta_continuous P hA n₁ c₁,theta_continuous P hA n₂ c₂,alpha_continuous P hA n₁ c₃,
    alpha_continuous P hA n₂ c₄⟩

/-- `σ = U(s)`. -/
theorem sigma_continuous : ContinuousOn (fun w => sigma P w.1 w.2.1 w.2.2) A :=
  (field_s P).along hA (continuousOn_const.prodMk ((field_U P).value.mono hA))

/-- `A_U = Π'∇_UU`. -/
theorem acceleration_continuous : ContinuousOn (fun w => acceleration P w.1 w.2.1 w.2.2) A := by
  obtain ⟨t₁,t₂,a₁,-⟩ := angles_continuous P hA
  have n₂ := (field_N' P).value.mono hA
  have u := (field_U P).value.mono hA
  refine ContinuousOn.congr ?_ fun w hw =>
    (Canonical.acceleration_eq P (hA hw).1.1 (mem_univ w.2.1) (mem_univ w.2.2)).2
  exact ((((field_sinSq P).value.mono hA).smul (projN_continuous P hA n₂ a₁)).add
    (projN_continuous P hA n₂ ((endo_continuous hA (t₁.sub t₂)).clm_apply u))).sub
      (((field_q P).value.mono hA).smul ((endo_continuous hA t₂).clm_apply u))

/-- `div_Σ U`. -/
theorem divergence_continuous :
    ContinuousOn (fun w => sliceDiv D (fun r => U P r w.2.1 w.2.2) w.1) A := by
  obtain ⟨t₁,t₂,a₁,a₂⟩ := angles_continuous P hA
  have s := (field_s P).value.mono hA
  have v := (field_V P).value.mono hA
  have g := (field_slice (D := D)).value.mono hA
  refine ContinuousOn.congr ?_ fun w hw =>
    Canonical.divergence_U P (hA hw).1.1 (mem_univ w.2.1) (mem_univ w.2.2)
  exact ((((trace_continuous hA t₁).sub (s.mul (trace_continuous hA t₂))).sub
    (s.mul ((g.clm_apply a₁).clm_apply v))).sub ((t₁.clm_apply v).clm_apply v)).sub
      ((g.clm_apply a₂).clm_apply ((field_U P).value.mono hA))

end Pair

end Curvature.Aggregation.GeometricRows
