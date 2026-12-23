import Curvature.AngularCutoff.Sector
import Curvature.Optical.Buffer.AngularCap
import Curvature.Optical.PhaseSlab.CutWeights

/-!
# Torsion and symbol estimates of a prepared angular cap

Definitions `st:fd115-2:heat-estimates` and `st:fd115-2:symbol-estimates`. Both are conditions on a
record of `st:fd115-2:notation` whose constants are arguments, so that they are chosen before the
slab, the frequency, the centre, the radius, the time, the level and the power of `b - 1`. Tensors
of an angle are extended by zero on `T` and on the normal of that angle, so that the tensors of two
angles are compared at the same point in the same metric. The observer length of such a tensor is
its spatial Hilbert length.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer.AngularCap

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Dispersive (angularD)
open PhaseSlab (size tau amplitude covE face)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀} {F : CapChoices}
    {S h η I₀ cs : ℝ} {j : ℕ} (D : AngularCap P F S h η I₀ cs j)

/-! ### Fields -/

/-- The torsion `ζ_ω`, extended by zero on T and on the normal `N_ω`. -/
def zeta (p : ℝ × Space) (θ : Sphere) : Lin (ℝ × Space) ℝ := (D.phase.jet p θ).zeta

/-- The form `χ_ω`, extended by zero on T and on the normal `N_ω`. -/
def chi (p : ℝ × Space) (θ : Sphere) : Form (ℝ × Space) := (D.phase.jet p θ).chi

/-- The projected metric `g_t(Π_ω·,·)`. -/
def screenMetric (p : ℝ × Space) (θ : Sphere) : Form (ℝ × Space) := (D.phase.jet p θ).gamma

/-- `d_ω = δ̄ = k(N_ω,N_ω) - N_ω(log n)`. -/
def d (p : ℝ × Space) (θ : Sphere) : ℝ := (D.phase.jet p θ).d

/-- The second form `k` of the slices, extended by zero on T. -/
def second (p : ℝ × Space) : Form (ℝ × Space) :=
  (D.slab.k p).bilinearComp (.snd ℝ ℝ Space) (.snd ℝ ℝ Space)

/-- The form `(X,Y) ↦ g_t(∇_X N_ω,Y)` of the slice derivative of the normal, extended by zero
on T. -/
def normalGrad (p : ℝ × Space) (θ : Sphere) : Form (ℝ × Space) :=
  (D.slab.slice p).bilinearComp ((covE D.slab p fun q => D.N q θ).comp
    ((ContinuousLinearMap.inr ℝ ℝ Space).comp (.snd ℝ ℝ Space))) (.snd ℝ ℝ Space)

/-- The function `log n`. -/
def logLapse (p : ℝ × Space) : ℝ := Real.log (D.slab.n p)

/-- The spacetime differential `dc_ω` of the amplitude `c_ω = b_ω⁻¹τ_ω`. -/
def dAmplitude (p : ℝ × Space) (θ : Sphere) : Lin (ℝ × Space) ℝ :=
  diff (Time.Domain.closedInterval D.pos) (fun q => amplitude D.phase q θ) p

/-- The sum `‖·‖_{*,ω}` of the own-face and the own-section norms with exponent two. -/
def starNorm (θ : Sphere) (H : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := D.ownNorm 2 θ H + D.secNorm 2 θ H

/-- The extended torsion vanishes on T and N, and on the screen it is `½𝐠(𝐃_{L̲}L,·)`. -/
theorem zeta_spec {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    D.zeta p θ (D.slab.T p) = 0 ∧ D.zeta p θ (D.phase.N p θ) = 0 ∧
      ∀ X ∈ PhaseSlab.screen D.phase p θ, D.zeta p θ X =
        1/2 * D.slab.metric p (D.slab.cov p (fun q => D.phase.L q θ) (D.phase.B p θ)) X := by
  have hl := D.phase.laws (p := p) hp (mem_univ θ)
  refine ⟨?_,?_,fun X hX => (D.torsion hp θ hX hX).2.1⟩
  · have h1 := hl.zeta_proj (D.phase.jet p θ).T
    rw [hl.proj_T,map_zero] at h1
    exact h1.symm
  · have h1 := hl.zeta_proj (D.phase.jet p θ).N
    rw [hl.proj_N,map_zero] at h1
    exact h1.symm

/-- `d_ω - d_ν = 2k(N_ν,ΔN) + k(ΔN,ΔN) - g(∇log n,ΔN)` for `ΔN = N_ω - N_ν`. -/
theorem d_increment {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ ν : Sphere) :
    D.d p θ - D.d p ν = 2 * D.slab.k p (D.N p ν) (D.N p θ - D.N p ν) +
      D.slab.k p (D.N p θ - D.N p ν) (D.N p θ - D.N p ν) -
        D.slab.slice p (D.slab.grad p D.logLapse) (D.N p θ - D.N p ν) := by
  have h1 (α : Sphere) : D.d p α = D.slab.k p (D.N p α) (D.N p α) -
      D.slab.slice p (D.slab.grad p D.logLapse) (D.N p α) := by
    have h2 : (D.phase.jet p α).qn = D.slab.slice p (D.slab.grad p D.logLapse) (D.N p α) := by
      refine (PhaseSlab.diff_slice D.phase.smooth_logn hp D.slab (D.N p α)).trans ?_
      exact (D.slab.grad_pair hp D.logLapse (D.N p α)).symm
    rw [← h2]
    rfl
  have hT (v : Space) : D.slab.metric p (D.slab.T p) ((0:ℝ),v) = 0 := by
    rw [PhaseSlab.T_pair D.slab hp,mul_zero,neg_zero]
  have h3 : D.slab.k p (D.N p θ) (D.N p ν) = D.slab.k p (D.N p ν) (D.N p θ) :=
    (D.phase.laws (p := p) hp (mem_univ θ)).k_symm (hT _) (hT _)
  rw [h1,h1]
  simp only [map_sub,sub_apply]
  rw [h3]
  ring

/-! ### The estimates -/

/-- Definition `st:fd115-2:heat-estimates`. For every cap `B_ν` of radius `δ`, every `ω ∈ B_ν` and
every level v the difference of the extended torsions at the same point satisfies
`‖ι(ζ_ω - ζ_ν)‖ ≤ Cηδ^{1/2}` in `L²(dt dA_t)` on the face `{u_ω = v}`. The constant C is an argument
and does not depend on the centre or the scale. -/
def HeatEstimates (C : ℝ) : Prop := ∀ ν : Sphere, ∀ θ ∈ (D.spectral ν).cap, ∀ v : ℝ,
  eLpNorm (fun q => size D.slab q (one (P.ι q.2 • (D.zeta q θ - D.zeta q ν)))) 2
    (face D.phase v θ) ≤ ENNReal.ofReal (C * η * (D.spectral ν).δ ^ (1/2 : ℝ))

/-- Definition `st:fd115-2:symbol-estimates`. The constants `C` and `C_a` are common to every power
q, angle, centre, radius, time and level. For each increment the centre ν and the radius
`0 < r ≤ c_F` are arbitrary and ω lies in the closed cap `B(ν,r)`. -/
structure SymbolEstimates (C : ℝ) (Ca : ℝ → ℝ) : Prop where
  C_pos : 0 < C
  Ca_pos : ∀ a ∈ F.powers, 0 < Ca a
  /-- `F = τ, τg_t(Π·,·), c` are bounded by `Cη`. -/
  tau_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ ν, |tau D.phase p ν| ≤ C*η
  metric_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ ν,
    size D.slab p (two (tau D.phase p ν • D.screenMetric p ν)) ≤ C*η
  amplitude_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ ν, |amplitude D.phase p ν| ≤ C*η
  /-- `‖F_ω - F_ν‖_{*,ω} ≤ Cηr` for the same fields. -/
  tau_increment : ∀ ν, ∀ r ∈ Ioc 0 (aperture P I₀), ∀ θ ∈ AngularCutoff.Sector.cap ν r,
    D.starNorm θ (fun q => ‖tau D.phase q θ - tau D.phase q ν‖ₑ) ≤ ENNReal.ofReal (C*η*r)
  metric_increment : ∀ ν, ∀ r ∈ Ioc 0 (aperture P I₀), ∀ θ ∈ AngularCutoff.Sector.cap ν r,
    D.starNorm θ (fun q => ‖size D.slab q (two (tau D.phase q θ • D.screenMetric q θ -
      tau D.phase q ν • D.screenMetric q ν))‖ₑ) ≤ ENNReal.ofReal (C*η*r)
  amplitude_increment : ∀ ν, ∀ r ∈ Ioc 0 (aperture P I₀), ∀ θ ∈ AngularCutoff.Sector.cap ν r,
    D.starNorm θ (fun q => ‖amplitude D.phase q θ - amplitude D.phase q ν‖ₑ) ≤
      ENNReal.ofReal (C*η*r)
  /-- `‖χ_ω - χ_ν‖ ≤ Cηr` on the own faces. -/
  chi_increment : ∀ ν, ∀ r ∈ Ioc 0 (aperture P I₀), ∀ θ ∈ AngularCutoff.Sector.cap ν r,
    D.ownNorm 2 θ (fun q => ‖size D.slab q (two (D.chi q θ - D.chi q ν))‖ₑ) ≤
      ENNReal.ofReal (C*η*r)
  /-- `‖d_ω - d_ν‖_{*,ω} ≤ Cηr`, see `d_increment`. -/
  d_increment_le : ∀ ν, ∀ r ∈ Ioc 0 (aperture P I₀), ∀ θ ∈ AngularCutoff.Sector.cap ν r,
    D.starNorm θ (fun q => ‖D.d q θ - D.d q ν‖ₑ) ≤ ENNReal.ofReal (C*η*r)
  /-- `k` and `∇log n` are bounded by `Cη`. -/
  second_le : ∀ θ, D.starNorm θ (fun q => ‖size D.slab q (two (D.second q))‖ₑ) ≤
    ENNReal.ofReal (C*η)
  logLapse_le : ∀ θ, D.starNorm θ (fun q => ‖D.gradLength D.logLapse q‖ₑ) ≤ ENNReal.ofReal (C*η)
  /-- `sup_v Q(d_ν) ≤ Cη` in the labels of the centre. -/
  d_trace : ∀ (ν : Sphere) (a : NormalizedPhase.AngularBasis ν) (v : ℝ),
    D.Q a v (fun q => D.d q ν) ≤ ENNReal.ofReal (C*η)
  /-- The spatial derivatives of `b`, `τ` and `N`. -/
  b_space : ∀ θ, D.secNorm 2 θ (fun q => ‖D.gradLength (fun q => D.b q θ) q‖ₑ) ≤
    ENNReal.ofReal (C*η)
  tau_space : ∀ θ, D.secNorm 2 θ (fun q => ‖D.gradLength (fun q => tau D.phase q θ) q‖ₑ) ≤
    ENNReal.ofReal (C*η)
  normal_space : ∀ θ, D.secNorm 2 θ (fun q => ‖size D.slab q (two (D.normalGrad q θ))‖ₑ) ≤
    ENNReal.ofReal (C*η)
  /-- The angular derivatives of `τ`, and of `b` on the region `K₂`. -/
  tau_angle : ∀ θ, D.secNorm 2 θ (fun q => ‖angularD (tau D.phase q) θ‖ₑ) ≤ ENNReal.ofReal (C*η)
  b_angle : ∀ θ, D.secNorm 2 θ (D.outer.indicator fun q => ‖D.db q θ‖ₑ) ≤ ENNReal.ofReal (C*η)
  /-- The weights `F = ιb^aτβ^q` with the size `e_q = η64^{-q}`. -/
  weight_le : ∀ a ∈ F.powers, ∀ (q : ℕ) (p : ℝ × Space), p.1 ∈ Icc 0 S → ∀ ν,
    |D.Ga a q p ν| ≤ Ca a * D.weight q
  weight_increment : ∀ a ∈ F.powers, ∀ (q : ℕ) (ν : Sphere), ∀ r ∈ Ioc 0 (aperture P I₀),
    ∀ θ ∈ AngularCutoff.Sector.cap ν r,
      D.starNorm θ (fun p => ‖D.Ga a q p θ - D.Ga a q p ν‖ₑ) ≤
        ENNReal.ofReal (Ca a * D.weight q * r)
  weight_space : ∀ a ∈ F.powers, ∀ (q : ℕ) (θ : Sphere),
    D.secNorm 2 θ (fun p => ‖D.gradLength (fun p => D.Ga a q p θ) p‖ₑ) ≤
      ENNReal.ofReal (Ca a * D.weight q)
  weight_angle : ∀ a ∈ F.powers, ∀ (q : ℕ) (θ : Sphere),
    D.secNorm 2 θ (fun p => ‖angularD (D.Ga a q p) θ‖ₑ) ≤ ENNReal.ofReal (Ca a * D.weight q)
  /-- `‖c‖_∞ + sup_ω(‖c_ω‖ + ‖dc_ω‖) ≤ Cη` on the own faces, with the observer length of `dc`. -/
  amplitude_total : (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ, ‖amplitude D.phase p θ‖ₑ) +
    (⨆ θ, (D.ownNorm 2 θ (fun q => ‖amplitude D.phase q θ‖ₑ) +
      D.ownNorm 2 θ (fun q => ‖size D.slab q (one (D.dAmplitude q θ))‖ₑ))) ≤ ENNReal.ofReal (C*η)

end Curvature.Optical.Buffer.AngularCap
