import Curvature.Aggregation.OrientedGram.JointRows

/-!
# The rows of the two adjoint identities as symbols

For Lemma `st:p1-adjoint:identity`. For two jointly smooth families `f, g` put `F = f_ω`, `G = g_ω'`
at the frequencies `ξ = λω`, `ξ' = λ'ω'`. The input `aa'FG`, the traces `c₊FG`, `C F U(G)`, the five
terms of the first and the six terms of the second bulk term are functions of the point and of
`(ξ,ξ')`. Each of them is jointly continuous on the closed slab times a set of pairs with
`ξ, ξ' ≠ 0` and `q ≠ 0`, and it vanishes off the support of `f`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (joint_continuousOn)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-! ### The rows -/

section Rows

variable (P : SpherePhase D) (f g : Event → Sphere → ℂ) (q : Event) (z : Space × Space)

/-- The input `aa'FG` at the frequencies `(ξ,ξ')`. -/
def inputRow : ℂ := inputTerm P q (unit z.1) (unit z.2) (fun p => f p (unit z.1))
  fun p => g p (unit z.2)

/-- The trace `c₊FG` of the first identity. -/
def firstTrace : ℂ := Canonical.flux₁ P q (unit z.1) (unit z.2) ‖z.2‖ (fun p => f p (unit z.1))
  fun p => g p (unit z.2)

/-- The trace `C F U(G)` of the second identity. -/
def secondTrace : ℂ := Canonical.flux₂ P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖
  (fun p => f p (unit z.1)) fun p => g p (unit z.2)

/-- The rows `c₊(LF)G`, `c₊F L'G`, `c₊F U(G)`, `c₊qF N'G`, `c₊(τ - Lq/q)FG`. -/
def firstRow (i : Fin 5) : ℂ := firstTerm P q (unit z.1) (unit z.2) ‖z.2‖
  (fun p => f p (unit z.1)) (fun p => g p (unit z.2)) i

/-- The rows `C(VF)U(G)`, `Cq(NF)U(G)`, `C(LF)U(G)`, `C F U(L'G)`, `C F[L',U]G` and
`C(τ' - d' - 2L'q/q)F U(G)`. -/
def secondRow (i : Fin 6) : ℂ := secondTerm P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖
  (fun p => f p (unit z.1)) (fun p => g p (unit z.2)) i

end Rows

/-! ### Joint continuity -/

variable {P : SpherePhase D} {f g : Event → Sphere → ℂ} {K₀ : Set Space} {Q : Set (Space × Space)}

namespace PairSymbol

variable {B B' : Event → Space × Space → ℂ}

theorem add (h : PairSymbol J K₀ Q B) (h' : PairSymbol J K₀ Q B') :
    PairSymbol J K₀ Q fun q z => B q z + B' q z :=
  ⟨h.continuous.add h'.continuous,fun q hq hq' z hz => by
    rw [h.off q hq hq' z hz,h'.off q hq hq' z hz,add_zero]⟩

theorem sum {n : ℕ} {B : Fin n → Event → Space × Space → ℂ} (h : ∀ i, PairSymbol J K₀ Q (B i)) :
    PairSymbol J K₀ Q fun q z => ∑ i, B i q z :=
  ⟨continuousOn_finsetSum _ fun i _ => (h i).continuous,fun q hq hq' z hz =>
    Finset.sum_eq_zero fun i _ => (h i).off q hq hq' z hz⟩

end PairSymbol

variable (hf : P.JointFunction f) (hg : P.JointFunction g) (hK : IsClosed K₀)
    (h₀ : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → ∀ θ, f q θ = 0)
    (hQ : ∀ z ∈ Q, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hq : ∀ q ∈ side J.carrier Space, ∀ z ∈ Q, Canonical.q P q (unit z.1) (unit z.2) ≠ 0)

set_option quotPrecheck false in
local notation "𝓑" => side J.carrier Space ×ˢ Q

include hQ hq in
/-- The coefficients `c₊ = ia/(λ'q)`, `C = 1/(λλ'q²)`, `τ - Lq/q` and `τ' - d' - 2L'q/q`. -/
theorem coefficients_continuous :
    ContinuousOn (fun p : Event × (Space × Space) =>
      Canonical.cPlus P p.1 (unit p.2.1) (unit p.2.2) ‖p.2.2‖) 𝓑 ∧
    ContinuousOn (fun p : Event × (Space × Space) =>
      (Canonical.cPair P p.1 (unit p.2.1) (unit p.2.2) ‖p.2.1‖ ‖p.2.2‖ : ℂ)) 𝓑 ∧
    ContinuousOn (fun p : Event × (Space × Space) =>
      (firstCoefficient P p.1 (unit p.2.1) (unit p.2.2) : ℂ)) 𝓑 ∧
    ContinuousOn (fun p : Event × (Space × Space) =>
      (secondCoefficient P p.1 (unit p.2.1) (unit p.2.2) : ℂ)) 𝓑 := by
  obtain ⟨⟨a₁,-⟩,⟨t₁,t₂,d₂⟩,⟨l₁,l₂⟩,-⟩ := frame_continuous P hQ
  obtain ⟨cq,-,-,dq,-⟩ := angle_continuous P hQ
  have hc {W : Event × (Space × Space) → ℝ} (h : ContinuousOn W 𝓑) :
      ContinuousOn (fun p => (W p : ℂ)) 𝓑 := Complex.continuous_ofReal.comp_continuousOn h
  have n₁ : ContinuousOn (fun p : Event × (Space × Space) => ‖p.2.1‖) 𝓑 :=
    (continuous_norm.comp (continuous_fst.comp continuous_snd)).continuousOn
  have n₂ : ContinuousOn (fun p : Event × (Space × Space) => ‖p.2.2‖) 𝓑 :=
    (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousOn
  have z₁ (p : Event × (Space × Space)) (hp : p ∈ 𝓑) : ‖p.2.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hQ _ hp.2).1
  have z₂ (p : Event × (Space × Space)) (hp : p ∈ 𝓑) : ‖p.2.2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hQ _ hp.2).2
  have z₃ (p : Event × (Space × Space)) (hp : p ∈ 𝓑) := hq _ hp.1 _ hp.2
  refine ⟨?_,?_,?_,?_⟩
  · exact (continuousOn_const.mul (hc a₁)).div (hc (n₂.mul cq)) fun p hp =>
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (z₂ p hp) (z₃ p hp))
  · exact hc (continuousOn_const.div ((n₁.mul n₂).mul (cq.pow 2)) fun p hp =>
      mul_ne_zero (mul_ne_zero (z₁ p hp) (z₂ p hp)) (pow_ne_zero 2 (z₃ p hp)))
  · exact hc (t₁.sub ((dq.clm_apply l₁).div cq z₃))
  · exact hc ((t₂.sub d₂).sub ((continuousOn_const.mul (dq.clm_apply l₂)).div cq z₃))

include hf hg hK h₀ hQ hq

/-- All rows of the two identities are jointly continuous on the closed slab and vanish off the
support of `f`. -/
theorem row_symbols : PairSymbol J K₀ Q (inputRow P f g) ∧
    PairSymbol J K₀ Q (firstTrace P f g) ∧ PairSymbol J K₀ Q (secondTrace P f g) ∧
    (∀ i, PairSymbol J K₀ Q fun q z => firstRow P f g q z i) ∧
    ∀ i, PairSymbol J K₀ Q fun q z => secondRow P f g q z i := by
  obtain ⟨⟨a₁,a₂⟩,-,⟨l₁,l₂⟩,n₁,n₂⟩ := frame_continuous P hQ
  obtain ⟨cq,cU,cV,-,-⟩ := angle_continuous P hQ
  obtain ⟨c₁,c₂,c₃,c₄⟩ := coefficients_continuous (P := P) hQ hq
  have hc {W : Event × (Space × Space) → ℝ} (h : ContinuousOn W 𝓑) :
      ContinuousOn (fun p => (W p : ℂ)) 𝓑 := Complex.continuous_ofReal.comp_continuousOn h
  have hg' : P.JointFunction fun q θ => diff J (fun p => g p θ) q (P.L q θ) :=
    Dispersive.Rays.joint_diff hg Dispersive.Rays.joint_L
  have F : ContinuousOn (fun p : Event × (Space × Space) => f p.1 (unit p.2.1)) 𝓑 :=
    left_continuous hQ (joint_continuousOn hf)
  have G : ContinuousOn (fun p : Event × (Space × Space) => g p.1 (unit p.2.2)) 𝓑 :=
    right_continuous hQ (joint_continuousOn hg)
  have DF : ContinuousOn (fun p : Event × (Space × Space) =>
      (diff J (fun q => f q (unit p.2.1)) p.1 : ℝ × Space →L[ℝ] ℂ)) 𝓑 :=
    left_continuous hQ (joint_derivative hf)
  have DG : ContinuousOn (fun p : Event × (Space × Space) =>
      (diff J (fun q => g q (unit p.2.2)) p.1 : ℝ × Space →L[ℝ] ℂ)) 𝓑 :=
    right_continuous hQ (joint_derivative hg)
  have DH : ContinuousOn (fun p : Event × (Space × Space) => (diff J (fun q =>
      diff J (fun r => g r (unit p.2.2)) q (P.L q (unit p.2.2))) p.1 : ℝ × Space →L[ℝ] ℂ)) 𝓑 :=
    right_continuous hQ (joint_derivative hg')
  have UG : ContinuousOn (fun p : Event × (Space × Space) =>
      Canonical.pairD P p.1 (unit p.2.1) (unit p.2.2) fun q => g q (unit p.2.2)) 𝓑 :=
    DG.clm_apply cU
  have v₁ (q) (hq : q ∈ side J.carrier Space) (hq' : q.2 ∉ K₀) (θ) := h₀ q hq hq' θ
  have v₂ (q) (hq : q ∈ side J.carrier Space) (hq' : q.2 ∉ K₀) (θ) (v : ℝ × Space) :
      diff J (fun p => f p θ) q v = 0 :=
    DFunLike.congr_fun (derivative_off hK (fun p hp hp' => h₀ p hp hp' θ) hq hq') v
  refine ⟨⟨(hc (a₁.mul a₂)).mul (F.mul G),?_⟩,⟨c₁.mul (F.mul G),?_⟩,⟨c₂.mul (F.mul UG),?_⟩,
    fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩⟩
  · intro q hq hq' z _
    simp only [inputRow,inputTerm,v₁ q hq hq',zero_mul,mul_zero]
  · intro q hq hq' z _
    simp only [firstTrace,Canonical.flux₁,v₁ q hq hq',zero_mul,mul_zero]
  · intro q hq hq' z _
    simp only [secondTrace,Canonical.flux₂,v₁ q hq hq',zero_mul,mul_zero]
  · fin_cases i
    · exact c₁.mul ((DF.clm_apply l₁).mul G)
    · exact c₁.mul (F.mul (DG.clm_apply l₂))
    · exact c₁.mul (F.mul UG)
    · exact c₁.mul (((hc cq).mul F).mul (DG.clm_apply n₂))
    · exact c₁.mul (c₃.mul (F.mul G))
  · intro q hq hq' z _
    fin_cases i <;>
      simp [firstRow,firstTerm,v₁ q hq hq',v₂ q hq hq']
  · fin_cases i
    · exact c₂.mul ((DF.clm_apply cV).mul UG)
    · exact c₂.mul (((hc cq).mul (DF.clm_apply n₁)).mul UG)
    · exact c₂.mul ((DF.clm_apply l₁).mul UG)
    · exact c₂.mul (F.mul (DH.clm_apply cU))
    · exact c₂.mul (F.mul (DG.clm_apply (bracket_continuous P hQ)))
    · exact c₂.mul (c₄.mul (F.mul UG))
  · intro q hq hq' z _
    fin_cases i <;>
      simp [secondRow,secondTerm,v₁ q hq hq',v₂ q hq hq']

end Curvature.Aggregation.OrientedGram
