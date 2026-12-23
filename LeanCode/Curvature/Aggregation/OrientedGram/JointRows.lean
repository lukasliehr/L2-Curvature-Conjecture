import Curvature.Aggregation.OrientedGram.AnnularWeights
import Curvature.Aggregation.OrientedGram.PairTerms
import Curvature.Aggregation.PhaseTransport.Slots

/-!
# Joint continuity of the expanded rows

For Lemma `st:p1-adjoint:identity`. The terms of the two adjoint identities, with `ω = ξ/|ξ|`,
`λ = |ξ|` and `ω' = ξ'/|ξ'|`, `λ' = |ξ'|`, are jointly continuous in the point of the closed slab
and in the pair `(ξ,ξ')`, where the two frequencies do not vanish and `q ≠ 0`. This contains the one
sided derivatives of the jointly smooth families at the two faces, the second derivative `U(L'G)`
and the bracket `[L',U]`. Off the support of the two families all terms vanish.
-/

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open IsManifold (maximalAtlas)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (joint_continuousOn)
open Slab (side)

/-- A function of a point of the closed slab and of two frequencies in `Q`, jointly continuous and
equal to zero over the complement of `K₀`. -/
structure PairSymbol (J : Time.Domain) (K₀ : Set Space) (Q : Set (Space × Space))
    (B : Event → Space × Space → ℂ) : Prop where
  continuous : ContinuousOn (fun p : Event × (Space × Space) => B p.1 p.2)
    (side J.carrier Space ×ˢ Q)
  off : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → ∀ z ∈ Q, B q z = 0

variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D}

/-! ### Jointly smooth families of one angle -/

section Single

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Event → Sphere → W}

private theorem joint_slab_value {f : Event → W} (hf : ContDiffOn ℝ ∞ f (side J.carrier Space)) :
    P.JointFunction fun q _ => f q := fun χ hχ ψ hψ => by
  have h : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  exact hf.comp ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
    (h.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => (mem_patchK.mp hq.1).2))
      fun q hq => ⟨(mem_patchK.mp hq.1).1,mem_univ _⟩

/-- The spacetime differential of a jointly smooth function is jointly continuous. -/
theorem joint_derivative (hf : P.JointFunction f) :
    ContinuousOn (fun p : Event × Sphere => (diff J (fun q => f q p.2) p.1 : ℝ × Space →L[ℝ] W))
      (side J.carrier Space ×ˢ univ) :=
  continuousOn_clm_apply.mpr fun _ => joint_continuousOn (Dispersive.Rays.joint_diff hf
    (PhaseTransport.joint_constant (Buffer.vector_of_contDiff contDiffOn_const)))

/-- The values of a jointly smooth vector field in the global chart are jointly smooth. -/
theorem joint_value {Y : Event → Sphere → ℝ × Space} (hY : P.JointVector Y) :
    P.JointFunction Y := fun χ hχ ψ hψ => by
  have h := Dispersive.Rays.joint_diff (P := P) (joint_slab_value (f := fun q : Event => q)
    contDiffOn_id) hY χ hχ ψ hψ
  refine h.congr fun q hq => ?_
  have hq' : (PositivePhase.base χ q : Event) ∈ side J.carrier Space :=
    ⟨(mem_patchK.mp hq.1).1,mem_univ _⟩
  have e : diff J (fun q : Event => q) (PositivePhase.base χ q) =
      ContinuousLinearMap.id ℝ (ℝ × Space) :=
    fderivWithin_id (Buffer.side_unique J _ hq')
  exact (DFunLike.congr_fun e (Y (PositivePhase.base χ q) (ψ.symm q.2))).symm

theorem joint_complex {f : Event → Sphere → ℝ} (hf : P.JointFunction f) :
    P.JointFunction fun q θ => (f q θ : ℂ) := fun χ hχ ψ hψ =>
  Complex.ofRealCLM.contDiff.comp_contDiffOn (hf χ hχ ψ hψ)

theorem joint_smooth (hf : P.JointFunction f) (θ : Sphere) :
    ContDiffOn ℝ ∞ (fun q => f q θ) (side J.carrier Space) := by
  have h : SmoothFunction J Space fun q => f q θ := PhaseSlab.joint_slab hf (mem_univ θ)
  have h₁ : chartAt Space (0:Space) ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space :=
    IsManifold.chart_mem_maximalAtlas _
  exact (h _ h₁).mono fun q hq => ⟨hq,mem_univ _,mem_univ _⟩

/-- Off the closed set `K₀` a function that vanishes there has the differential zero. -/
theorem derivative_off {f : Event → W} {K₀ : Set Space} (hK : IsClosed K₀)
    (h₀ : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → f q = 0) {q : Event}
    (hq : q ∈ side J.carrier Space) (hq' : q.2 ∉ K₀) :
    (diff J f q : ℝ × Space →L[ℝ] W) = 0 := by
  have h : f =ᶠ[𝓝[side J.carrier Space] q] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_univ.prod hK.isOpen_compl).mem_nhds ⟨mem_univ _,hq'⟩)] with p hp hp'
    exact h₀ p hp hp'.2
  refine (h.fderivWithin_eq (h₀ q hq hq')).trans ?_
  exact fderivWithin_const_apply 0

end Single

/-! ### Two frequencies -/

section Pair

variable {Q : Set (Space × Space)} (hQ : ∀ z ∈ Q, z.1 ≠ 0 ∧ z.2 ≠ 0)

set_option quotPrecheck false in
local notation "𝓑" => side J.carrier Space ×ˢ Q

section Factors

variable {W : Type*} [TopologicalSpace W] {h : Event × Sphere → W}
include hQ

theorem left_continuous (hc : ContinuousOn h (side J.carrier Space ×ˢ univ)) :
    ContinuousOn (fun p : Event × (Space × Space) => h (p.1,unit p.2.1)) 𝓑 :=
  hc.comp (continuousOn_fst.prodMk (unit_continuousOn.comp
    (continuous_fst.comp continuous_snd).continuousOn fun _ hp => (hQ _ hp.2).1))
      fun _ hp => ⟨hp.1,mem_univ _⟩

theorem right_continuous (hc : ContinuousOn h (side J.carrier Space ×ˢ univ)) :
    ContinuousOn (fun p : Event × (Space × Space) => h (p.1,unit p.2.2)) 𝓑 :=
  hc.comp (continuousOn_fst.prodMk (unit_continuousOn.comp
    (continuous_snd.comp continuous_snd).continuousOn fun _ hp => (hQ _ hp.2).2))
      fun _ hp => ⟨hp.1,mem_univ _⟩

end Factors

variable (P)

private theorem normal_joint : P.JointFunction fun q θ => ((0:ℝ),PhaseSlab.normal P q θ) :=
  joint_value Dispersive.Rays.joint_N

private theorem ray_joint : P.JointFunction P.L := joint_value Dispersive.Rays.joint_L

include hQ

/-- The lapse, the expansion, `d'`, the null directions and the normals of the two angles. -/
theorem frame_continuous :
    (ContinuousOn (fun p : Event × (Space × Space) => Canonical.a P p.1 (unit p.2.1)) 𝓑 ∧
      ContinuousOn (fun p : Event × (Space × Space) => Canonical.a P p.1 (unit p.2.2)) 𝓑) ∧
    (ContinuousOn (fun p : Event × (Space × Space) => PhaseSlab.tau P p.1 (unit p.2.1)) 𝓑 ∧
      ContinuousOn (fun p : Event × (Space × Space) => PhaseSlab.tau P p.1 (unit p.2.2)) 𝓑 ∧
      ContinuousOn (fun p : Event × (Space × Space) => (P.jet p.1 (unit p.2.2)).d) 𝓑) ∧
    (ContinuousOn (fun p : Event × (Space × Space) => P.L p.1 (unit p.2.1)) 𝓑 ∧
      ContinuousOn (fun p : Event × (Space × Space) => P.L p.1 (unit p.2.2)) 𝓑) ∧
    (ContinuousOn (fun p : Event × (Space × Space) =>
        ((0:ℝ),PhaseSlab.normal P p.1 (unit p.2.1))) 𝓑 ∧
      ContinuousOn (fun p : Event × (Space × Space) =>
        ((0:ℝ),PhaseSlab.normal P p.1 (unit p.2.2))) 𝓑) := by
  have hb := joint_continuousOn (PhaseSlab.joint_b (P := P))
  have ha : ContinuousOn (fun p : Event × Sphere => Canonical.a P p.1 p.2)
      (side J.carrier Space ×ˢ univ) := hb.inv₀ fun p hp => (P.b_pos hp.1.1 (mem_univ _)).ne'
  have ht := joint_continuousOn (PhaseSlab.joint_tau P)
  have hd := joint_continuousOn (Dispersive.Rays.joint_d (P := P))
  have hL := joint_continuousOn (ray_joint P)
  have hN := joint_continuousOn (normal_joint P)
  exact ⟨⟨left_continuous hQ ha,right_continuous hQ ha⟩,
    ⟨left_continuous hQ ht,right_continuous hQ ht,right_continuous hQ hd⟩,
    ⟨left_continuous hQ hL,right_continuous hQ hL⟩,left_continuous hQ hN,right_continuous hQ hN⟩

/-- The scalars `q`, the vectors `U, V` and the differential of `q`. -/
theorem angle_continuous :
    ContinuousOn (fun p : Event × (Space × Space) =>
      Canonical.q P p.1 (unit p.2.1) (unit p.2.2)) 𝓑 ∧
    ContinuousOn (fun p : Event × (Space × Space) =>
      ((0:ℝ),Canonical.U P p.1 (unit p.2.1) (unit p.2.2))) 𝓑 ∧
    ContinuousOn (fun p : Event × (Space × Space) =>
      ((0:ℝ),Canonical.V P p.1 (unit p.2.1) (unit p.2.2))) 𝓑 ∧
    ContinuousOn (fun p : Event × (Space × Space) =>
      (diff J (fun r => Canonical.q P r (unit p.2.1) (unit p.2.2)) p.1 : ℝ × Space →L[ℝ] ℝ)) 𝓑 ∧
    ContinuousOn (fun p : Event × (Space × Space) => (diff J (fun r =>
      ((0:ℝ),Canonical.U P r (unit p.2.1) (unit p.2.2))) p.1 : ℝ × Space →L[ℝ] ℝ × Space)) 𝓑 := by
  obtain ⟨-,-,-,n₁,n₂⟩ := frame_continuous P hQ
  have m₀ := Buffer.metric_contDiff D
  have m₁ : ContinuousOn (fun p : Event × (Space × Space) => D.metric p.1) 𝓑 :=
    m₀.continuousOn.comp continuousOn_fst fun p hp => hp.1
  have m₂ : ContinuousOn (fun p : Event × (Space × Space) =>
      fderivWithin ℝ D.metric (side J.carrier Space) p.1) 𝓑 :=
    (m₀.continuousOn_fderivWithin (Buffer.side_unique J) (by simp)).comp continuousOn_fst
      fun p hp => hp.1
  have e₁ (p : Event) (θ θ' : Sphere) : Canonical.s P p θ θ' =
      D.metric p (0,PhaseSlab.normal P p θ) (0,PhaseSlab.normal P p θ') := by
    rw [PhaseSlab.metric_slice]
    simp [Canonical.s]
  have cs : ContinuousOn (fun p : Event × (Space × Space) =>
      Canonical.s P p.1 (unit p.2.1) (unit p.2.2)) 𝓑 :=
    ((m₁.clm_apply n₁).clm_apply n₂).congr fun p _ => e₁ _ _ _
  have eU (p : Event) (θ θ' : Sphere) : ((0:ℝ),Canonical.U P p θ θ') =
      ((0:ℝ),PhaseSlab.normal P p θ) - Canonical.s P p θ θ' • ((0:ℝ),PhaseSlab.normal P p θ') :=
    Prod.ext (by simp) (by simp [Canonical.U])
  have eV (p : Event) (θ θ' : Sphere) : ((0:ℝ),Canonical.V P p θ θ') =
      ((0:ℝ),PhaseSlab.normal P p θ') - Canonical.s P p θ θ' • ((0:ℝ),PhaseSlab.normal P p θ) :=
    Prod.ext (by simp) (by simp [Canonical.V])
  have d₁ := left_continuous hQ (joint_derivative (normal_joint P))
  have d₂ := right_continuous hQ (joint_derivative (normal_joint P))
  have hN (θ : Sphere) := joint_smooth (normal_joint P) θ
  have hs (θ θ' : Sphere) : ContDiffOn ℝ ∞ (fun p => Canonical.s P p θ θ')
      (side J.carrier Space) :=
    ((m₀.clm_apply (hN θ)).clm_apply (hN θ')).congr fun p _ => e₁ p θ θ'
  have ds {q : Event} (hq : q ∈ side J.carrier Space) (θ θ' : Sphere) (v : ℝ × Space) :
      diff J (fun r => Canonical.s P r θ θ') q v =
        fderivWithin ℝ D.metric (side J.carrier Space) q v (0,PhaseSlab.normal P q θ)
            (0,PhaseSlab.normal P q θ') +
          D.metric q (diff J (fun r => ((0:ℝ),PhaseSlab.normal P r θ)) q v)
            (0,PhaseSlab.normal P q θ') +
          D.metric q (0,PhaseSlab.normal P q θ)
            (diff J (fun r => ((0:ℝ),PhaseSlab.normal P r θ')) q v) := by
    have hu := Buffer.side_unique J q hq
    have h₁ := (point_differentiable hq m₀).hasFDerivWithinAt
    have h₂ := (point_differentiable hq (hN θ)).hasFDerivWithinAt
    have h₃ := (point_differentiable hq (hN θ')).hasFDerivWithinAt
    have h₄ := DFunLike.congr_fun (((h₁.clm_apply h₂).clm_apply h₃).fderivWithin hu) v
    have h₅ : diff J (fun r => Canonical.s P r θ θ') q = fderivWithin ℝ (fun r =>
        D.metric r (0,PhaseSlab.normal P r θ) (0,PhaseSlab.normal P r θ'))
          (side J.carrier Space) q :=
      congrArg (fun f : Event → ℝ => fderivWithin ℝ f (side J.carrier Space) q)
        (funext fun r => e₁ r θ θ')
    rw [h₅,h₄]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
    refine (add_comm _ _).trans ?_
    exact congrArg (fun x : ℝ => x + D.metric q (0,PhaseSlab.normal P q θ)
      (diff J (fun r => ((0:ℝ),PhaseSlab.normal P r θ')) q v)) (add_comm _ _)
  have dq (q : Event) (θ θ' : Sphere) :
      (diff J (fun r => Canonical.q P r θ θ') q : ℝ × Space →L[ℝ] ℝ) =
        diff J (fun r => Canonical.s P r θ θ') q := fderivWithin_sub_const _
  have c₄ : ContinuousOn (fun p : Event × (Space × Space) =>
      (diff J (fun r => Canonical.s P r (unit p.2.1) (unit p.2.2)) p.1 : ℝ × Space →L[ℝ] ℝ)) 𝓑 := by
    refine continuousOn_clm_apply.mpr fun v => ?_
    refine ContinuousOn.congr ?_ fun p hp => ds hp.1 _ _ v
    exact ((((m₂.clm_apply continuousOn_const).clm_apply n₁).clm_apply n₂).add
      ((m₁.clm_apply (d₁.clm_apply continuousOn_const)).clm_apply n₂)).add
        ((m₁.clm_apply n₁).clm_apply (d₂.clm_apply continuousOn_const))
  refine ⟨cs.sub continuousOn_const,(n₁.sub (cs.smul n₂)).congr fun p _ => eU _ _ _,
    (n₂.sub (cs.smul n₁)).congr fun p _ => eV _ _ _,c₄.congr fun p _ => dq _ _ _,?_⟩
  refine continuousOn_clm_apply.mpr fun v => ?_
  have dU {q : Event} (hq : q ∈ side J.carrier Space) (θ θ' : Sphere) :
      diff J (fun r => ((0:ℝ),Canonical.U P r θ θ')) q v =
        diff J (fun r => ((0:ℝ),PhaseSlab.normal P r θ)) q v -
          (Canonical.s P q θ θ' • diff J (fun r => ((0:ℝ),PhaseSlab.normal P r θ')) q v +
            diff J (fun r => Canonical.s P r θ θ') q v • ((0:ℝ),PhaseSlab.normal P q θ')) := by
    have hu := Buffer.side_unique J q hq
    have h₁ := (point_differentiable hq (hs θ θ')).hasFDerivWithinAt
    have h₂ := (point_differentiable hq (hN θ)).hasFDerivWithinAt
    have h₃ := (point_differentiable hq (hN θ')).hasFDerivWithinAt
    have h₄ := DFunLike.congr_fun ((h₂.sub (h₁.smul h₃)).fderivWithin hu) v
    have h₅ : diff J (fun r => ((0:ℝ),Canonical.U P r θ θ')) q = fderivWithin ℝ (fun r =>
        ((0:ℝ),PhaseSlab.normal P r θ) - Canonical.s P r θ θ' • ((0:ℝ),PhaseSlab.normal P r θ'))
          (side J.carrier Space) q :=
      congrArg (fun f : Event → ℝ × Space => fderivWithin ℝ f (side J.carrier Space) q)
        (funext fun r => eU r θ θ')
    rw [h₅]
    exact h₄
  refine ContinuousOn.congr ?_ fun p hp => dU hp.1 _ _
  exact (d₁.clm_apply continuousOn_const).sub ((cs.smul (d₂.clm_apply continuousOn_const)).add
    ((c₄.clm_apply continuousOn_const).smul n₂))

/-- The bracket `[L',U]` is jointly continuous. -/
theorem bracket_continuous : ContinuousOn (fun p : Event × (Space × Space) =>
    bracket P p.1 (unit p.2.1) (unit p.2.2)) 𝓑 := by
  obtain ⟨-,-,⟨-,l₂⟩,-⟩ := frame_continuous P hQ
  obtain ⟨-,u,-,-,dU⟩ := angle_continuous P hQ
  exact (dU.clm_apply l₂).sub ((right_continuous hQ (joint_derivative (ray_joint P))).clm_apply u)

end Pair

end Curvature.Aggregation.OrientedGram
