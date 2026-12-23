import Curvature.Optical.MassiveShear.Differentiation.Commuted
import Curvature.Optical.MassiveShear.Residual.Outgoing
import Curvature.Optical.MassiveShear.Residual.Quadratic

/-!
# The residual pair and its angular derivative at a point

For `st:fd116-2:angular-equations`. Subtracting the block equation of `U = (X,V)` from the
Codazzi row of `(χ̂,0)` gives the real form of `(D+i)(Y,-V) = (iχ̂,√2(-β+𝒬))`. Its angular
derivative has the second component `√2(-D_ωβ + (D_NY)(·,A) + D_ω𝒬 - 𝔗)`. The variation of `β`,
the outgoing row of the shear and `2N = L - B` remove the outgoing curvature.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open Bel.Null (Index)
open Heat.Parameter (Time)
open PhaseSlab (chiHat tau)
open Sharp (X)
open _root_.Curvature.Chart (Form)

/-! ### Symmetric trace-free screen tensors -/

section Algebra

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem ScreenField.neg {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    P.ScreenField fun p θ => -F p θ := by
  refine (congrArg P.ScreenField ?_).mpr (ScreenField.const_smul hF (-1))
  funext p θ
  module

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem nabla_sub {F F' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (h : P.ScreenTensor θ F)
    (h' : P.ScreenTensor θ F') (hp : p.1 ∈ J.carrier) :
    P.nabla θ (fun q => F q - F' q) p = P.nabla θ F p - P.nabla θ F' p := by
  ext m
  rw [PositivePhase.nabla_apply,ScreenTensor.DP_sub h h' hp]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- `2D_N = D_L - D_B`. -/
theorem DP_normal (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) : P.DP θ T p (P.N p θ) =
    (2⁻¹ : ℝ) • (P.DP θ T p (P.L p θ) - P.DP θ T p (P.B p θ)) := by
  let Q : (ℝ × E) →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ := (pullL (P.proj p θ)).comp
    (D.covT p fun p' => AngularGeometry.pull (P.proj p' θ) (T p'))
  change Q (P.N p θ) = (2⁻¹ : ℝ) • (Q (P.L p θ) - Q (P.B p θ))
  rw [← map_sub,← map_smul]
  refine congrArg Q ?_
  change P.N p θ = (2⁻¹ : ℝ) • ((D.T p + P.N p θ) - (D.T p - P.N p θ))
  module

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem stf_zero : (P.jet p θ).stf 0 = 0 := by
  simpa using (P.jet p θ).stf_sub 0 0

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- The trace-free part of a screen tensor is a screen tensor. -/
theorem stf_screen {T : (ℝ × E) [×2]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T) :
    AngularGeometry.pull (P.proj p θ) ((P.jet p θ).stf T) = (P.jet p θ).stf T := by
  have hh (X : ℝ × E) : (P.jet p θ).proj ((P.jet p θ).proj X) = (P.jet p θ).proj X :=
    (P.laws hp hθ).proj_proj X
  have ht (X Y : ℝ × E) : T ![P.proj p θ X,P.proj p θ Y] = T ![X,Y] := by
    conv_rhs => rw [← hT,pull_apply]
    refine congrArg T (funext fun i => ?_)
    fin_cases i <;> rfl
  have ht' (m : Fin 2 → ℝ × E) : T m = T ![m 0,m 1] := congrArg T (funext fun i => by
    fin_cases i <;> rfl)
  ext m
  rw [pull_apply]
  simp only [Jet.stf,smul_apply,sub_apply,add_apply,swap_apply,two_apply,Jet.gamma_apply]
  rw [ht' (fun i => P.proj p θ (m i)),ht' m,ht,ht]
  change 2⁻¹ * (_ - _ * D.metric p ((P.jet p θ).proj ((P.jet p θ).proj (m 0)))
    ((P.jet p θ).proj ((P.jet p θ).proj (m 1)))) = _
  rw [hh,hh]
  rfl

/-- The trace-free part is a projection. -/
theorem stf_idem {T : (ℝ × E) [×2]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T) :
    (P.jet p θ).stf ((P.jet p θ).stf T) = (P.jet p θ).stf T := by
  obtain ⟨e,h,-,-⟩ := exists_pair (P := P) hp hθ
  have h₁ := stf_screen hp hθ hT
  refine screen_ext hp hθ h (stf_screen hp hθ h₁) h₁ fun w => ?_
  have hw : (fun i => e (w i)) = ![e (w 0),e (w 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hw,stf_pair hp hθ h h₁]
  simp only [stf_pair hp hθ h hT,Fin.sum_univ_two]
  generalize w 0 = a
  generalize w 1 = c
  fin_cases a <;> fin_cases c <;> simp <;> ring

/-- A tensor which agrees with its trace-free part is symmetric. -/
theorem stf_symmetric {T : (ℝ × E) [×2]→L[ℝ] ℝ} (hs : (P.jet p θ).stf T = T) (X Y : ℝ × E) :
    T ![X,Y] = T ![Y,X] := by
  have hg : (P.jet p θ).gamma X Y = (P.jet p θ).gamma Y X := by
    rw [Jet.gamma_apply,Jet.gamma_apply]
    exact (P.laws hp hθ).symm _ _
  have h (X Y : ℝ × E) : T ![X,Y] = 2⁻¹ * (T ![X,Y] + T ![Y,X] -
      contr (P.jet p θ).g 0 0 T ![] * (P.jet p θ).gamma X Y) := by
    refine (DFunLike.congr_fun hs.symm ![X,Y]).trans ?_
    rw [Jet.stf]
    simp only [smul_apply,sub_apply,add_apply,swap_apply,two_apply]
    rfl
  have h₁ := h X Y
  have h₂ := h Y X
  rw [← hg] at h₂
  linarith

/-- A screen tensor which agrees with its trace-free part has trace zero. -/
theorem stf_traceFree {T : (ℝ × E) [×2]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T)
    (hs : (P.jet p θ).stf T = T) : D.contract p 0 0 T ![] = 0 := by
  obtain ⟨e,h,-,-⟩ := exists_pair (P := P) hp hθ
  have h₁ : D.contract p 0 0 T ![] = ∑ b, T ![e b,e b] := by
    refine (contract_pair hp hθ h hT ![]).trans (Finset.sum_congr rfl fun b _ => congrArg T ?_)
    funext i
    fin_cases i <;> rfl
  have h₂ := stf_pair hp hθ h hT 0 0
  rw [hs,if_pos rfl,Fin.sum_univ_two] at h₂
  rw [h₁,Fin.sum_univ_two]
  linarith

theorem dang_neg_screen (ϑ : TangentSpace 𝓘(ℝ,G) θ) {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}
    (hF : P.ScreenField F) : P.dang p (fun θ => -F p θ) θ ϑ = -P.dang p (F p) θ ϑ := by
  have h := dang_const_smul hp hθ ϑ hF (-1)
  have h₀ : (fun θ => -F p θ) = fun θ => (-1:ℝ) • F p θ := by
    funext θ
    module
  rw [h₀,h]
  module

theorem angularCommutator_neg (ϑ : TangentSpace 𝓘(ℝ,G) θ)
    {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    angularCommutator P (fun p θ => -F p θ) p θ ϑ = -angularCommutator P F p θ ϑ := by
  have h₀ : (fun p θ => -F p θ) = fun p θ => (-1:ℝ) • F p θ := by
    funext p θ
    module
  ext m
  rw [h₀,angularCommutator_apply hp hθ ϑ (ScreenField.const_smul hF (-1)),neg_apply,
    angularCommutator_apply hp hθ ϑ hF,DP_const_smul hp hθ hF (-1),neg_add,
    ← Finset.sum_neg_distrib]
  simp only [smul_apply,smul_eq_mul]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)

/-- The angular derivative of the equation `(D+i)(Y,-V) = (iC,√2Q)` in real tensors. -/
theorem residual_commuted (ϑ : TangentSpace 𝓘(ℝ,G) θ) {Y C : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ}
    {V Q : ℝ × M → A → (ℝ × E) [×1]→L[ℝ] ℝ} (hY : P.ScreenField Y) (hC : P.ScreenField C)
    (hV : P.ScreenField V) (hQ : P.ScreenField Q)
    (he : ∀ θ, blockExpr P θ (fun p => Y p θ) (fun p => -V p θ) p =
      (Y p θ - C p θ,√2 • Q p θ - -V p θ)) :
    (blockExpr P θ (fun p => P.dang p (Y p) θ ϑ) (fun p => P.dang p (fun θ => -V p θ) θ ϑ) p).1 -
        P.dang p (Y p) θ ϑ =
      -(P.dang p (C p) θ ϑ + √2 • (P.jet p θ).stf (angularCommutator P V p θ ϑ)) ∧
    (blockExpr P θ (fun p => P.dang p (Y p) θ ϑ) (fun p => P.dang p (fun θ => -V p θ) θ ϑ) p).2 +
        P.dang p (fun θ => -V p θ) θ ϑ =
      √2 • (P.dang p (Q p) θ ϑ - D.contract p 0 0 (angularCommutator P Y p θ ϑ)) := by
  have hv := ScreenField.neg hV
  have h := angular_block hp hθ ϑ hY hv
  have he₁ : (fun θ => (blockExpr P θ (fun p => Y p θ) (fun p => -V p θ) p).1) = fun θ =>
      Y p θ - C p θ := funext fun θ => congrArg Prod.fst (he θ)
  have he₂ : (fun θ => (blockExpr P θ (fun p => Y p θ) (fun p => -V p θ) p).2) = fun θ =>
      √2 • Q p θ - -V p θ := funext fun θ => congrArg Prod.snd (he θ)
  rw [he₁,he₂,ScreenField.dang_sub hY hC hp hθ ϑ,
    ScreenField.dang_sub (ScreenField.const_smul hQ √2) hv hp hθ ϑ,
    dang_const_smul hp hθ ϑ hQ √2] at h
  obtain ⟨h₁,h₂⟩ := components_sub h
  have hn : (P.jet p θ).stf (-angularCommutator P V p θ ϑ) =
      -(P.jet p θ).stf (angularCommutator P V p θ ϑ) := by
    have := (P.jet p θ).stf_sub 0 (angularCommutator P V p θ ϑ)
    rwa [stf_zero,zero_sub,zero_sub] at this
  have k₁ (f c s : (ℝ × E) [×2]→L[ℝ] ℝ) : f - c - s - f = -(c + s) := by abel
  have k₂ (a d b : (ℝ × E) [×1]→L[ℝ] ℝ) : a - d - b + d = a - b := by abel
  rw [h₁,h₂]
  constructor
  · change _ - √2 • -(P.jet p θ).stf (angularCommutator P (fun p θ => -V p θ) p θ ϑ) - _ = _
    rw [angularCommutator_neg hp hθ ϑ hV,hn,neg_neg]
    exact k₁ _ _ _
  · change _ - √2 • D.contract p 0 0 (angularCommutator P Y p θ ϑ) + _ = _
    rw [smul_sub]
    exact k₂ _ _ _

end Algebra

/-! ### The tensors of the differentiated equation -/

/-- The one-form `Ξ = (3/2)(ρA♭ + ς ε·A)` for `A = d_ωN(ν)`, with `(ε·A)(X) = ε(X,A)` for the
positive area form `ε` of the screen. -/
def Geometry.curvatureXi {S : ℝ} (G : Geometry S) (p : ℝ × Space) (θ : Sphere)
    (ν : TangentSpace 𝓘(ℝ,X) θ) : (ℝ × Space) →L[ℝ] ℝ :=
  (3/2 : ℝ) • (G.phase.rho p θ • G.slab.metric p (G.phase.W p θ ν) +
    G.phase.sigma G.o p θ • G.phase.rotated G.o p θ (G.phase.W p θ ν))

section Tensors

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (t : Time S) (p : ℝ × Space) (θ : Sphere)
    (ν : TangentSpace 𝓘(ℝ,X) θ)

/-- The one-form `𝔗 = A♭(Θ:Y) - (tr Θ)Y(·,A) + Y(Θ(A,·)♯,·) - Θ(Y(A,·)♯,·)` for `A = d_ωN(ν)`. -/
def Prepared.residualTwist : (ℝ × Space) →L[ℝ] ℝ :=
  twist D.slab p (D.phase.jet p θ).theta (untwo (D.residual U p θ)) (D.phase.W p θ ν)

/-- The real tensor `D_ωχ̂ + √2[D_ω,d_P]Z|_stf`. For `V = -iZ` its product with `i` is
`g₁ = iD_ωχ̂ - √2[D_ω,d_P]V|_stf`. -/
def Prepared.residualFirst : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  D.phase.dang p (fun θ => two (chiHat D.phase p θ)) θ ν +
    √2 • (D.phase.jet p θ).stf (angularCommutator D.phase (D.at Z t) p θ ν)

/-- The one-form `g₂/√2 = -Ξ - ½(D_Bχ̂)(·,A) - ½(τ+d)χ̂(·,A) - (D_NX)(·,A) + D_ω𝒬 - 𝔗`. -/
def Prepared.residualSecond : (ℝ × Space) →L[ℝ] ℝ :=
  -D.curvatureXi p θ ν - (1/2 : ℝ) • (untwo (D.phase.DP θ (fun q => two (chiHat D.phase q θ)) p
      (D.phase.B p θ))).flip (D.phase.W p θ ν) -
    (1/2 : ℝ) • (tau D.phase p θ + (D.phase.jet p θ).d) •
      (chiHat D.phase p θ).flip (D.phase.W p θ ν) -
    (untwo (D.phase.DP θ (fun q => D.at U t q θ) p (D.phase.N p θ))).flip (D.phase.W p θ ν) +
    D.phase.dang₁ p (D.quadratic p) θ ν - D.residualTwist U p θ ν

end Tensors

/-! ### The real equations -/

section Equations

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (θ : Sphere)
    (t : Time S)
include H

/-- The residual formed with the smooth extension of `X`. -/
theorem Prepared.Split.residual_field : D.phase.ScreenField (D.residual (D.at U t)) :=
  ScreenField.sub (chiHat_screen D.phase) (H.fields t).1

theorem Prepared.Split.residual_value (x : Space) :
    D.residual (D.at U t) (t.val,x) = D.residual U (t.val,x) := funext fun θ => by
  rw [Geometry.residual,Geometry.residual,(H.at_value t x θ).1]

theorem Prepared.Split.residual_stf (x : Space) :
    (D.phase.jet (t.val,x) θ).stf (D.residual (D.at U t) (t.val,x) θ) =
      D.residual (D.at U t) (t.val,x) θ := by
  have hp : (t.val,x).1 ∈ Icc 0 S := t.property
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  rw [Geometry.residual,Jet.stf_sub,H.at_stf t x θ,chiHat_stf D.phase hp hθ,
    stf_idem hp hθ ((chi_screen D.phase).screen _ hp θ hθ)]

/-- The angular derivative of the residual is symmetric and trace-free. -/
theorem Prepared.Split.residual_angular_stf (ν : TangentSpace 𝓘(ℝ,X) θ) (x : Space) :
    (D.phase.jet (t.val,x) θ).stf (D.phase.dang (t.val,x) (D.residual (D.at U t) (t.val,x)) θ ν) =
      D.phase.dang (t.val,x) (D.residual (D.at U t) (t.val,x)) θ ν := by
  have h₁ := dang_stf (P := D.phase) (p := (t.val,x)) t.property (mem_univ θ) ν (H.residual_field t)
  rw [← h₁,funext fun θ => H.residual_stf θ t x]

/-- The derivative of the residual along the slice is symmetric and trace-free. -/
theorem Prepared.Split.residual_slice_stf (x : Space) {Y : ℝ × Space} (hY : Y.1 = 0) :
    (D.phase.jet (t.val,x) θ).stf
        (D.phase.DP θ (fun p => D.residual (D.at U t) p θ) (t.val,x) Y) =
      D.phase.DP θ (fun p => D.residual (D.at U t) p θ) (t.val,x) Y := by
  have hu := H.residual_field t
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₁ := DP_stf (P := D.phase) (p := (t.val,x)) t.property hθ hu Y
  exact h₁.symm.trans (DP_slice t.property hθ
    (hu.stf.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (hu.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (fun x => H.residual_stf θ t x) hY)

/-- The real form of `(D+i)(Y,-V) = (iχ̂,√2(-β+𝒬))` at a point of the slab, with `Z = iV`. -/
theorem Prepared.Split.residual_block (x : Space) :
    blockExpr D.phase θ (fun p => D.residual (D.at U t) p θ) (fun p => -D.at Z t p θ) (t.val,x) =
      (D.residual (D.at U t) (t.val,x) θ - two (chiHat D.phase (t.val,x) θ),
        √2 • (AngularGeometry.one (quad D.phase (t.val,x) θ) -
          AngularGeometry.one (D.phase.beta (t.val,x) θ)) -
          -D.at Z t (t.val,x) θ) := by
  have hp : (t.val,x).1 ∈ Icc 0 S := t.property
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨hu,hz⟩ := H.fields t
  obtain ⟨h₁,h₂⟩ := H.real_equation θ t x
  have k₁ := nabla_sub (screen_tensor (chiHat_screen D.phase) hθ) (screen_tensor hu hθ) hp
  have k₂ := nabla_sub (ScreenTensor.zero (P := D.phase) (r := 1) hθ) (screen_tensor hz hθ) hp
  have k₃ : D.phase.nabla θ (fun _ => (0 : (ℝ × Space) [×1]→L[ℝ] ℝ)) (t.val,x) = 0 :=
    Sheet.nabla_zero (G := D.toGeometry) (t.val,x) hp
  simp only [zero_sub] at k₂
  rw [k₃,zero_sub] at k₂
  have h₃ : blockExpr D.phase θ (fun p => D.residual (D.at U t) p θ) (fun p => -D.at Z t p θ)
      (t.val,x) = contraction D.phase (t.val,x) θ
        (D.phase.nabla θ (fun p => two (chiHat D.phase p θ)) (t.val,x)) 0 -
          blockExpr D.phase θ (fun p => D.at U t p θ) (fun p => D.at Z t p θ) (t.val,x) := by
    rw [blockExpr,blockExpr,← contraction_sub,zero_sub,← k₂,← k₁]
    rfl
  have h₄ := div_shear (P := D.phase) hp hθ D.vacuum
  have hr : (√2)⁻¹ = √2 * 2⁻¹ := by
    rw [inv_eq_iff_eq_inv,mul_inv,inv_inv,eq_comm,inv_mul_eq_iff_eq_mul₀ (by positivity)]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  rw [h₃]
  refine Prod.ext ?_ ?_
  · change √2 • -(D.phase.jet (t.val,x) θ).stf 0 - (blockExpr D.phase θ (fun p => D.at U t p θ)
      (fun p => D.at Z t p θ) (t.val,x)).1 = _
    rw [h₁,stf_zero,neg_zero,smul_zero,Geometry.residual]
    abel_nf
  · change √2 • D.slab.contract (t.val,x) 0 0
      (D.phase.nabla θ (fun p => two (chiHat D.phase p θ)) (t.val,x)) - (blockExpr D.phase θ
        (fun p => D.at U t p θ) (fun p => D.at Z t p θ) (t.val,x)).2 = _
    rw [h₄,eq_sub_of_add_eq h₂,Geometry.sourceForm,hr,map_add,map_sub,map_smul,map_smul]
    module

/-- `-D_ωβ + (D_NY)(·,A) + D_ω𝒬 - 𝔗` without the outgoing curvature. -/
theorem Prepared.Split.residual_second (ν : TangentSpace 𝓘(ℝ,X) θ) (x : Space) :
    D.phase.dang₁ (t.val,x) (quad D.phase (t.val,x)) θ ν -
      D.phase.dang₁ (t.val,x) (D.phase.beta (t.val,x)) θ ν -
        (twist D.slab (t.val,x) (D.phase.jet (t.val,x) θ).theta
            (untwo (D.residual (D.at U t) (t.val,x) θ)) (D.phase.W (t.val,x) θ ν) -
          untwo (D.phase.DP θ (fun q => D.residual (D.at U t) q θ) (t.val,x)
            (D.phase.N (t.val,x) θ)) (D.phase.W (t.val,x) θ ν)) =
      D.residualSecond U t (t.val,x) θ ν := by
  have hp : (t.val,x).1 ∈ Icc 0 S := t.property
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hs := H.residual_slice_stf θ t x (Y := D.phase.N (t.val,x) θ) rfl
  have h₁ : untwo (D.phase.DP θ (fun q => D.residual (D.at U t) q θ) (t.val,x)
      (D.phase.N (t.val,x) θ)) (D.phase.W (t.val,x) θ ν) =
        (untwo (D.phase.DP θ (fun q => D.residual (D.at U t) q θ) (t.val,x)
          (D.phase.N (t.val,x) θ))).flip (D.phase.W (t.val,x) θ ν) :=
    ContinuousLinearMap.ext fun X => by
      rw [ContinuousLinearMap.flip_apply,untwo_apply,untwo_apply]
      exact stf_symmetric hp hθ hs _ _
  have h₂ : D.phase.DP θ (fun q => D.residual (D.at U t) q θ) (t.val,x) (D.phase.N (t.val,x) θ) =
      (2⁻¹ : ℝ) • (-((tau D.phase (t.val,x) θ + (D.phase.jet (t.val,x) θ).d) •
        two (chiHat D.phase (t.val,x) θ)) - two (D.phase.alpha (t.val,x) θ) -
          D.phase.DP θ (fun q => two (chiHat D.phase q θ)) (t.val,x) (D.phase.B (t.val,x) θ)) -
        D.phase.DP θ (fun q => D.at U t q θ) (t.val,x) (D.phase.N (t.val,x) θ) := by
    refine (ScreenTensor.DP_sub (screen_tensor (chiHat_screen D.phase) hθ)
      (screen_tensor (H.fields t).1 hθ) hp _).trans ?_
    rw [DP_normal (P := D.phase) fun q => two (chiHat D.phase q θ),
      shear_outgoing (P := D.phase) hp hθ D.vacuum]
  rw [h₁,h₂,dang_beta hp hθ ν D.vacuum D.o,H.residual_value t x,PositivePhase.curvBeta,
    Prepared.residualSecond,Prepared.residualTwist,Geometry.curvatureXi]
  refine ContinuousLinearMap.ext fun Y => ?_
  simp only [sub_apply,add_apply,neg_apply,smul_apply,ContinuousLinearMap.flip_apply,map_sub,
    map_smul,map_neg,untwo_two,smul_eq_mul]
  change D.phase.dang₁ (t.val,x) (quad D.phase (t.val,x)) θ ν Y - _ - _ = _ +
    D.phase.dang₁ (t.val,x) (quad D.phase (t.val,x)) θ ν Y - _
  ring

set_option maxRecDepth 4000 in
/-- The angular derivative of the residual equation in real tensors. With `F = D_ωY` it is the real
form of `(D+i)(F,-D_ωV) = (g₁,g₂)`. -/
theorem Prepared.Split.residual_angular (ν : TangentSpace 𝓘(ℝ,X) θ) (x : Space) :
    (blockExpr D.phase θ (fun p => D.phase.dang p (D.residual (D.at U t) p) θ ν)
        (fun p => D.phase.dang p (fun θ => -D.at Z t p θ) θ ν) (t.val,x)).1 -
          D.phase.dang (t.val,x) (D.residual (D.at U t) (t.val,x)) θ ν =
      -D.residualFirst Z t (t.val,x) θ ν ∧
    (blockExpr D.phase θ (fun p => D.phase.dang p (D.residual (D.at U t) p) θ ν)
        (fun p => D.phase.dang p (fun θ => -D.at Z t p θ) θ ν) (t.val,x)).2 +
          D.phase.dang (t.val,x) (fun θ => -D.at Z t (t.val,x) θ) θ ν =
      √2 • AngularGeometry.one (D.residualSecond U t (t.val,x) θ ν) := by
  have hp : (t.val,x).1 ∈ Icc 0 S := t.property
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hy := H.residual_field t
  have hq := ScreenField.sub (quad_screen D.phase) (beta_screen D.phase)
  have h := residual_commuted (P := D.phase) (p := (t.val,x)) hp hθ ν hy (chiHat_screen D.phase)
    (H.fields t).2 hq fun θ => H.residual_block θ t x
  refine ⟨h.1,h.2.trans ?_⟩
  have hs (X Y : ℝ × Space) : D.residual (D.at U t) (t.val,x) θ ![X,Y] =
      D.residual (D.at U t) (t.val,x) θ ![Y,X] := stf_symmetric hp hθ (H.residual_stf θ t x) X Y
  have o₁ : D.phase.dang (t.val,x) (fun θ => AngularGeometry.one (quad D.phase (t.val,x) θ)) θ ν =
      AngularGeometry.one (D.phase.dang₁ (t.val,x) (quad D.phase (t.val,x)) θ ν) := by
    rw [PositivePhase.dang₁,one_unone]
  have o₂ : D.phase.dang (t.val,x) (fun θ => AngularGeometry.one (D.phase.beta (t.val,x) θ)) θ ν =
      AngularGeometry.one (D.phase.dang₁ (t.val,x) (D.phase.beta (t.val,x)) θ ν) := by
    rw [PositivePhase.dang₁,one_unone]
  rw [commutator_trace hp hθ ν hy hs,← H.residual_second θ t ν x,
    ScreenField.dang_sub (quad_screen D.phase) (beta_screen D.phase) hp hθ ν,o₁,o₂]
  simp only [map_sub]

end Equations

end Curvature.Optical.MassiveShear
