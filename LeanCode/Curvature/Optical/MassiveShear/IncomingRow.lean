import Curvature.Optical.MassiveShear.BlockNorm
import Curvature.Optical.MassiveShear.ScreenCurvature
import Curvature.Optical.PhaseSlab.Incoming

/-!
# The incoming row of the shear on the closed slab

For `st:fd116-2:incoming`. The Ricci identity for `L` in the directions `B` and a screen vector
gives `D^P_B χ = νχ + 2(d_Pζ+ζ⊗ζ) - χ̲χ + R(B,·,·,L)` at every point, including the caps. In a
vacuum the symmetric part of the curvature term is a multiple of the metric, so it disappears
from the symmetric trace-free part.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Bel.Null (Index axis)
open Chart (Form Lin)

section Local

open LocalOptics

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ}
    (hq : q ∈ P.R)
include hq

private theorem pair_screen {Y : V} (hY : P.proj q Y = Y) : P.g q.1 (P.L q) Y = 0 := by
  rw [← hY,← jet_L]
  exact (laws hq).L_pair Y

/-- `g(∇_Z L,Y) = χ(Z,Y) - g(Z,L)ζ(Y)` for a screen vector `Y`. -/
theorem along_pair (Z : V) {Y : V} (hY : P.proj q Y = Y) :
    P.g q.1 (P.cov P.L q Z) Y =
      (P.jet q).chi Z Y - P.g q.1 Z (P.L q) * (P.jet q).zeta Y := by
  have hz : P.g q.1 (P.sharp q (P.jet q).zeta) Y = (P.jet q).zeta Y := (laws hq).sharp_pair _ Y
  have h₁ : P.g q.1 (P.cov P.L q (P.proj q Z)) Y = (P.jet q).chi Z Y := by
    change _ = P.g q.1 (P.cov P.L q (P.proj q Z)) (P.proj q Y)
    rw [hY]
  have hs : Z = P.proj q Z - P.g q.1 Z (P.T q.1) • P.T q.1 + P.g q.1 Z (P.N q) • P.N q :=
    Jet.Laws.split (j := P.jet q) Z
  have hL : P.g q.1 Z (P.L q) = P.g q.1 Z (P.T q.1) + P.g q.1 Z (P.N q) := by
    rw [← map_add]
    simp [N]
  conv_lhs => rw [hs]
  rw [map_add,map_sub,map_smul,map_smul,row_T hq,row_N hq]
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  rw [h₁,pair_screen hq hY,hz,hL]
  ring

/-- `g(∇_X L,Z) = χ(X,Z) - κ(X)g(L,Z)` for a screen vector `X`. -/
theorem along_screen {X : V} (hX : P.proj q X = X) (Z : V) :
    P.g q.1 (P.cov P.L q X) Z =
      (P.jet q).chi X Z - (P.jet q).kappa X * P.g q.1 (P.L q) Z := by
  have h := row_proj hq X
  rw [hX] at h
  rw [h,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  exact congrArg (· - _) ((laws hq).sharp_pair _ Z)

/-- `g(∇_X(a^♯),Y) = (∇_X a)(Y)`. -/
theorem sharp_row {a : V × Θ → V →L[ℝ] ℝ} (ha : P.Smooth a) (X Y : V) :
    P.g q.1 (P.cov (fun q => P.sharp q (a q)) q X) Y =
      P.toLocalMetric.covT (fun q => one (a q)) q X ![Y] := by
  have hY : P.Smooth (fun _ => Y) := contDiffOn_const
  have h₁ := LocalMetric.compatible (P := P.toLocalMetric) (smooth_sharp ha) hY hq X
  have h₂ := eval_one ha hY hq X
  have h₃ : P.D (fun w => P.g w.1 (P.sharp w (a w)) Y) q = P.D (fun w => a w Y) q :=
    Patch.D_congr (fun w hw => (laws hw).sharp_pair (a w) Y) hq
  have h₄ : P.g q.1 (P.sharp q (a q)) (P.cov (fun _ => Y) q X) = a q (P.cov (fun _ => Y) q X) :=
    (laws hq).sharp_pair (a q) _
  change P.D (fun w => P.g w.1 (P.sharp w (a w)) Y) q X = _ at h₁
  rw [h₃,h₂] at h₁
  change _ = P.g q.1 (P.cov (fun q => P.sharp q (a q)) q X) Y +
    P.g q.1 (P.sharp q (a q)) (P.cov (fun _ => Y) q X) at h₁
  rw [h₄] at h₁
  linarith

/-- The form `χ` reads only the screen part of a vector. -/
theorem chi_read (Z Y : V) : (P.jet q).chi Z Y =
    (P.jet q).chi (P.sharp q ((P.g q.1 Z).comp (P.proj q))) Y := by
  have hL := laws hq
  have h := hL.proj_sharp (P.g q.1 Z)
  rw [show (P.jet q).sharp (P.g q.1 Z) = Z from hL.sharp_flat Z] at h
  exact (hL.chi_proj_left Z Y).symm.trans (congrArg (fun W => (P.jet q).chi W Y) h)

private theorem cov_B (X : V) :
    P.cov P.B q X = (2:ℝ) • P.cov P.Tq q X - P.cov P.L q X := by
  have h₁ : P.cov P.B q = P.cov P.Tq q - P.cov P.N q :=
    LocalMetric.cov_sub (P := P.toLocalMetric) smooth_Tq smooth_N hq
  have h₂ : P.cov P.N q = P.cov P.L q - P.cov P.Tq q :=
    LocalMetric.cov_sub (P := P.toLocalMetric) smooth_L smooth_Tq hq
  rw [h₁,h₂,sub_apply,sub_apply]
  module

/-- `g(∇_X B,L) = -2κ(X)` and `χ(∇_X B,Y) = -χ((2k_P+χ)(X)^♯,Y)` for a screen vector `X`. -/
private theorem incoming_screen {X : V} (hX : P.proj q X = X) (Y : V) :
    P.g q.1 (P.cov P.B q X) (P.L q) = -(2 * (P.jet q).kappa X) ∧
      (P.jet q).chi (P.cov P.B q X) Y =
        -P.mul q ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) (P.jet q).chi X Y := by
  have hL := laws hq
  constructor
  · have h₁ : P.g q.1 (P.cov P.Tq q X) (P.T q.1) = 0 := hL.DT_T X
    have h₂ : P.g q.1 (P.cov P.L q X) (P.L q) = 0 := by
      have h := hL.DL_L X
      rwa [jet_L] at h
    have h₃ : P.g q.1 (P.cov P.Tq q X) (P.N q) = -(P.jet q).kappa X := by
      have h := hL.k_N X
      rw [show (P.jet q).proj X = X from hX,Jet.k_apply] at h
      change -P.g q.1 (P.cov P.Tq q X) (P.N q) = _ at h
      linarith
    have hs : P.L q = P.T q.1 + P.N q := by simp [N]
    rw [cov_B hq,map_sub,map_smul,sub_apply,smul_apply,h₂,hs,map_add,h₁,h₃,smul_eq_mul]
    ring
  · rw [cov_B hq,map_sub,map_smul,sub_apply,smul_apply,chi_read hq (P.cov P.Tq q X),
      chi_read hq (P.cov P.L q X)]
    have h₁ : (P.g q.1 (P.cov P.Tq q X)).comp (P.proj q) = -(P.jet q).eta X := by
      ext W
      rw [neg_apply,Jet.eta_apply,show (P.jet q).proj X = X from hX,Jet.k_apply,neg_neg]
      rfl
    have h₂ : (P.g q.1 (P.cov P.L q X)).comp (P.proj q) = (P.jet q).chi X := by
      ext W
      rw [Jet.chi_apply,show (P.jet q).proj X = X from hX]
      rfl
    rw [h₁,h₂]
    change (2:ℝ) • (P.jet q).chi (P.sharp q (-(P.jet q).eta X)) Y -
      (P.jet q).chi (P.sharp q ((P.jet q).chi X)) Y =
        -(P.jet q).chi (P.sharp q (((2:ℝ) • (P.jet q).eta + (P.jet q).chi) X)) Y
    simp only [LocalOptics.sharp,add_apply,smul_apply,map_add,map_smul,map_neg,neg_apply,
      smul_eq_mul]
    ring

private theorem along_B (X : V) :
    P.cov (fun q => P.cov P.L q (P.B q)) q X =
      P.D (fun q => (P.jet q).nu) q X • P.L q + (P.jet q).nu • P.cov P.L q X +
        (2:ℝ) • P.cov (fun q => P.sharp q (P.jet q).zeta) q X := by
  have hs := smooth_sharp (P := P) smooth_zeta
  have h2 : P.Smooth (fun _ => (2:ℝ)) := contDiffOn_const
  have h : P.toLocalMetric.cov (fun q => P.cov P.L q (P.B q)) q =
      P.toLocalMetric.cov (fun q => (P.jet q).nu • P.L q +
        (2:ℝ) • P.sharp q (P.jet q).zeta) q :=
    LocalMetric.cov_congr (P := P.toLocalMetric) (fun w hw => row_B hw) hq
  change P.toLocalMetric.cov _ q X = _
  rw [h,LocalMetric.cov_add (P := P.toLocalMetric) (smooth_nu.smul smooth_L) (h2.smul hs) hq,
    add_apply,LocalMetric.cov_smul (P := P.toLocalMetric) smooth_nu smooth_L hq,
    LocalMetric.cov_smul (P := P.toLocalMetric) h2 hs hq,LocalMetric.D,LocalMetric.D,
    Patch.D_const,zero_apply,zero_smul,zero_add]

/-- The incoming derivative of a screen vector has the product `-2ζ(X)` with `L`. -/
private theorem pair_incoming {X : V} (hX : P.proj q X = X) :
    P.g q.1 (P.cov (fun w => P.proj w X) q (P.B q)) (P.L q) = -(2 * (P.jet q).zeta X) := by
  have hL := laws hq
  have h := LocalMetric.compatible (P := P.toLocalMetric) (smooth_proj.at X) smooth_L hq (P.B q)
  have h0 : P.D (fun w => P.g w.1 (P.proj w X) (P.L w)) q = 0 := by
    refine (Patch.D_congr (f' := fun _ => (0:ℝ)) (fun w hw => ?_) hq).trans (Patch.D_const _ _)
    have h := (laws hw).pair_L X
    rwa [jet_L] at h
  change P.D (fun w => P.g w.1 (P.proj w X) (P.L w)) q (P.B q) = _ at h
  rw [h0,zero_apply] at h
  change 0 = P.g q.1 (P.cov (fun w => P.proj w X) q (P.B q)) (P.L q) +
    P.g q.1 (P.proj q X) (P.cov P.L q (P.B q)) at h
  have hz : P.g q.1 X (P.sharp q (P.jet q).zeta) = (P.jet q).zeta X := by
    rw [P.symm _ hq.1]
    exact hL.sharp_pair _ X
  rw [hX,row_B hq,map_add,map_smul,map_smul,hz,P.symm _ hq.1 X,pair_screen hq hX] at h
  simp only [smul_eq_mul,mul_zero,zero_add] at h
  linarith

/-- The incoming derivative of the null second form in a product chart. -/
theorem local_chi_B (X₀ Y₀ : V) : P.DP₂ (fun q => (P.jet q).chi) q (P.B q) X₀ Y₀ =
    (P.jet q).nu * (P.jet q).chi X₀ Y₀ +
      2 * (P.DP₁ (fun q => (P.jet q).zeta) q (P.proj q X₀) Y₀ +
        (P.jet q).zeta X₀ * (P.jet q).zeta Y₀) +
      P.mul q ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) (P.jet q).chi X₀ Y₀ +
      P.four q.1 (P.B q) (P.proj q X₀) (P.proj q Y₀) (P.L q) := by
  have hL := laws hq
  set X := P.proj q X₀ with hXd
  set Y := P.proj q Y₀ with hYd
  have hX : P.proj q X = X := proj_proj hq X₀
  have hY : P.proj q Y = Y := proj_proj hq Y₀
  have sX : P.Smooth (fun w => P.proj w X) := smooth_proj.at X
  have sY : P.Smooth (fun w => P.proj w Y) := smooth_proj.at Y
  have hc := P.toLocalMetric.smooth_cov smooth_L
  set V₁ := P.cov (fun w => P.proj w X) q (P.B q) with hV₁
  set V₂ := P.cov (fun w => P.proj w Y) q (P.B q) with hV₂
  have he := eval_two smooth_chi sX sY hq (P.B q)
  have hr : P.D (fun w => (P.jet w).chi (P.proj w X) (P.proj w Y)) q (P.B q) =
      P.D (fun w => P.g w.1 (P.cov P.L w (P.proj w X)) (P.proj w Y)) q (P.B q) :=
    congrArg (fun B : V →L[ℝ] ℝ => B (P.B q)) (Patch.D_congr (fun w hw =>
      (((laws hw).chi_proj_left _ _).trans ((laws hw).chi_proj_right _ _))) hq)
  have hm := LocalMetric.compatible (P := P.toLocalMetric) (hc.apply sX) sY hq (P.B q)
  rw [hr] at he
  change P.D (fun w => P.g w.1 (P.cov P.L w (P.proj w X)) (P.proj w Y)) q (P.B q) = _ at hm
  rw [he] at hm
  simp only [hX,hY] at hm
  change P.toLocalMetric.covT (fun q => two (P.jet q).chi) q (P.B q) ![X,Y] +
    (P.jet q).chi V₁ Y + (P.jet q).chi X V₂ =
      P.g q.1 (P.cov (fun w => P.cov P.L w (P.proj w X)) q (P.B q)) Y +
        P.g q.1 (P.cov P.L q X) V₂ at hm
  have hi := LocalMetric.ricci_identity (P := P.toLocalMetric) smooth_L smooth_B sX hq
  have hi' : P.cov (fun w => P.cov P.L w (P.proj w X)) q (P.B q) =
      P.Rop q.1 (P.B q) X (P.L q) + (P.D (fun q => (P.jet q).nu) q X • P.L q +
        (P.jet q).nu • P.cov P.L q X +
          (2:ℝ) • P.cov (fun q => P.sharp q (P.jet q).zeta) q X) +
        (P.cov P.L q V₁ - P.cov P.L q (P.cov P.B q X)) := by
    have h := hi
    simp only [hX] at h
    rw [← along_B hq X,← map_sub,← h]
    change _ = _ - P.cov (fun q => P.cov P.L q (P.B q)) q X - P.cov P.L q (V₁ - _) + _ + _
    abel
  have hb := incoming_screen hq hX Y
  have h₁ := along_pair hq V₁ hY
  have h₂ := along_pair hq (P.cov P.B q X) hY
  have h₃ := along_screen hq hX V₂
  have h₄ := along_pair hq X hY
  have h₅ := sharp_row hq smooth_zeta X Y
  have hx : P.g q.1 X (P.L q) = 0 := by rw [P.symm _ hq.1]; exact pair_screen hq hX
  rw [pair_incoming hq hX] at h₁
  rw [hb.1,hb.2] at h₂
  rw [P.symm _ hq.1 (P.L q),pair_incoming hq hY] at h₃
  rw [hx,zero_mul,sub_zero] at h₄
  have hg : P.g q.1 (P.cov (fun w => P.cov P.L w (P.proj w X)) q (P.B q)) Y =
      P.four q.1 (P.B q) X Y (P.L q) + (P.jet q).nu * (P.jet q).chi X Y +
        2 * P.toLocalMetric.covT (fun q => one (P.jet q).zeta) q X ![Y] +
        (P.jet q).chi V₁ Y + 2 * (P.jet q).zeta X * (P.jet q).zeta Y +
        P.mul q ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) (P.jet q).chi X Y -
        2 * (P.jet q).kappa X * (P.jet q).zeta Y := by
    rw [hi']
    simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
    rw [h₁,h₂,h₄,h₅,pair_screen hq hY]
    change P.four q.1 (P.B q) X Y (P.L q) + _ + _ = _
    ring
  have hD : P.DP₂ (fun q => (P.jet q).chi) q (P.B q) X₀ Y₀ =
      P.toLocalMetric.covT (fun q => two (P.jet q).chi) q (P.B q) ![X,Y] := by
    rw [DP₂,untwo_apply,DP_eq screen_chi hq,pull_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hZ : P.DP₁ (fun q => (P.jet q).zeta) q X Y₀ =
      P.toLocalMetric.covT (fun q => one (P.jet q).zeta) q X ![Y] := by
    rw [DP₁,unone_apply,DP_eq screen_zeta hq,pull_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have hs : ∀ X Y, ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) (P.proj q X) Y =
      ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) X Y := fun X Y => by
    simp only [add_apply,smul_apply]
    rw [show (P.jet q).eta (P.proj q X) Y = _ from hL.eta_proj_left X Y,
      show (P.jet q).chi (P.proj q X) Y = _ from hL.chi_proj_left X Y]
  have hp : P.mul q ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) (P.jet q).chi X Y =
      P.mul q ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) (P.jet q).chi X₀ Y₀ := by
    change (P.jet q).chi (P.sharp q (((2:ℝ) • (P.jet q).eta + (P.jet q).chi) X)) Y =
      (P.jet q).chi (P.sharp q (((2:ℝ) • (P.jet q).eta + (P.jet q).chi) X₀)) Y₀
    rw [show ((2:ℝ) • (P.jet q).eta + (P.jet q).chi) X = _ from
      ContinuousLinearMap.ext (hs X₀)]
    exact hL.chi_proj_right _ _
  have hq' : (P.jet q).chi X Y = (P.jet q).chi X₀ Y₀ :=
    (hL.chi_proj_left _ _).trans (hL.chi_proj_right _ _)
  have hz (Z : V) : (P.jet q).zeta (P.proj q Z) = (P.jet q).zeta Z := hL.zeta_proj Z
  rw [hD,hZ,← hq',← hp,← hz X₀,← hz Y₀]
  rw [hg,h₃] at hm
  linarith

end Local

section Slab

open NormalSlab PositivePhase PhaseSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

include hp hθ

private theorem four_at (X Y Z U : ℝ × E) :
    D.four p X Y Z U = (P.optical p θ).four (P.point p θ).1 X Y Z U := by
  rw [NormalSlab.four,metric_at (P := P) hp hθ]
  rfl

/-- `D^P_B χ = νχ + 2(d_Pζ+ζ⊗ζ) + (2k_P+χ)χ + R(B,·,·,L)` at every point of the slab. -/
theorem chi_B (X Y : ℝ × E) : P.DP₂ θ (fun p => (P.jet p θ).chi) p (P.B p θ) X Y =
    (P.jet p θ).nu * (P.jet p θ).chi X Y +
      2 * (P.DP₁ θ (fun p => (P.jet p θ).zeta) p (P.proj p θ X) Y +
        (P.jet p θ).zeta X * (P.jet p θ).zeta Y) +
      D.mul p ((2:ℝ) • (P.jet p θ).eta + (P.jet p θ).chi) (P.jet p θ).chi X Y +
      D.four p (P.B p θ) (P.proj p θ X) (P.proj p θ Y) (P.L p θ) := by
  rw [DP₂_at (comp_chi (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)) hp hθ,
    DP₁_at (comp_zeta (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)) hp hθ,
    mul_at (P := P) hp hθ,four_at (P := P) hp hθ,proj_at hp hθ,L_at hp hθ,B_at hp hθ,
    jet_at hp hθ]
  exact local_chi_B (mem_point hp hθ) X Y

/-- In a vacuum the symmetric part of `R(B,·,·,L)` on the screen is a multiple of the metric. -/
theorem curvature_cross (hv : D.Vacuum) : ∃ ρ : ℝ, ∀ X Y : ℝ × E, P.proj p θ X = X →
    P.proj p θ Y = Y → D.four p (P.B p θ) X Y (P.L p θ) + D.four p (P.B p θ) Y X (P.L p θ) =
      ρ * D.metric p X Y := by
  let o : Orientation ℝ (ℝ × E) Slot := (PhaseSlab.observerBasis D p).orientation
  obtain ⟨b,h⟩ := P.exists_frame hp hθ o
  have hs := h.screenPair hp hθ
  have hI := ScreenAlgebra.identities (h.weyl hp hθ hv) (h.lorentz hp hθ) (h.oriented hp hθ)
  have hL : Bel.Null.outgoing b = P.L p θ := by
    rw [Bel.Null.outgoing,h.time,h.normal]
    rfl
  have hB : Bel.Null.incoming b = P.B p θ := by
    rw [Bel.Null.incoming,h.time,h.normal]
    rfl
  have hδ (a c : Index) : ScreenAlgebra.delta a c = D.metric p (axis b a) (axis b c) :=
    (hs.pair a c).symm
  have hε (a c : Index) : ScreenAlgebra.epsilon (D.flat p) o b a c =
      -ScreenAlgebra.epsilon (D.flat p) o b c a := by
    rw [ScreenAlgebra.epsilon_eq (h.lorentz hp hθ) (h.oriented hp hθ),
      ScreenAlgebra.epsilon_eq (h.lorentz hp hθ) (h.oriented hp hθ)]
    fin_cases a <;> fin_cases c <;> simp [Bel.Null.J]
  have hsymm (X Y : ℝ × E) : D.metric p X Y = D.metric p Y X := (P.laws hp hθ).symm X Y
  refine ⟨2 * Bel.Null.rho b (D.curv p),fun X Y hX hY => ?_⟩
  have h₀ (a c : Index) : D.four p (P.B p θ) (axis b a) (axis b c) (P.L p θ) +
      D.four p (P.B p θ) (axis b c) (axis b a) (P.L p θ) =
        2 * Bel.Null.rho b (D.curv p) * D.metric p (axis b a) (axis b c) := by
    have h₁ := hI.cross a c
    have h₂ := hI.cross c a
    rw [value_curv,hL,hB,hδ,hε] at h₁
    rw [value_curv,hL,hB,hδ,hsymm] at h₂
    rw [h₁,h₂]
    ring
  let S : Form (ℝ × E) := (((D.metric p).comp ((D.Rop p (P.B p θ)).flip (P.L p θ))))
  have hS (X Y : ℝ × E) : S X Y = D.four p (P.B p θ) X Y (P.L p θ) := rfl
  have h₁ (a : Index) : S (axis b a) Y + S.flip (axis b a) Y =
      2 * Bel.Null.rho b (D.curv p) * D.metric p (axis b a) Y :=
    pair_ext hp hθ hs (U := S (axis b a) + S.flip (axis b a))
      (W := (2 * Bel.Null.rho b (D.curv p)) • D.metric p (axis b a)) (h₀ a) hY
  exact pair_ext hp hθ hs (U := S.flip Y + S Y)
    (W := (2 * Bel.Null.rho b (D.curv p)) • (D.metric p).flip Y) h₁ hX

/-- The products in the incoming row of `χ`. -/
def _root_.Curvature.Optical.AngularGeometry.PositivePhase.rowB (P : PositivePhase D G O)
    (p : ℝ × M) (θ : A) (e : Index → ℝ × E) (a c : Index) : ℝ :=
  (P.jet p θ).nu * (P.jet p θ).chi (e a) (e c) +
    2 * ((P.jet p θ).zeta (e a) * (P.jet p θ).zeta (e c)) +
    ∑ b, (2 * (P.jet p θ).eta (e a) (e b) + (P.jet p θ).chi (e a) (e b)) *
      (P.jet p θ).chi (e b) (e c)

end Slab

end Curvature.Optical.MassiveShear
