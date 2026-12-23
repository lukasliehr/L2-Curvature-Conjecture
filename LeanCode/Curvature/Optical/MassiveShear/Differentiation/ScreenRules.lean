import Curvature.Optical.MassiveShear.BlockCommutators
import Curvature.Optical.MassiveShear.FixedTime
import Curvature.Optical.MassiveShear.ShearRow
import Curvature.Optical.PhaseSlab.Projected

/-!
# Smooth screen tensors from smooth screen fields

For `st:a19-massive-shear:differentiation`. The section gradient of a jointly smooth function, the
projected derivatives in the direction `bN` and in the angle, and the differential expression of the
second block are smooth screen tensors. The projected derivative is additive.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open ClosedData (coords)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ}

/-- The section gradient of a jointly smooth function is a jointly smooth screen tensor. -/
theorem gradP_screen {f : ℝ × M → A → ℝ} (hf : P.JointFunction f) :
    P.ScreenField fun p θ => AngularGeometry.one (P.gradP θ (fun q => f q θ) p) where
  smooth := .of fun ψ hψ => ⟨fun χ hχ q => AngularGeometry.one
    ((P.optics hχ hψ).gradP (functionIn χ ψ f) q),fun θ hθ =>
      ⟨fun χ hχ => (LocalOptics.screen_gradP (hf χ hχ ψ hψ)).smooth,fun χ hχ p hp hx => by
        ext m
        have h := (hf.comp hψ hθ).diff_value hθ hχ hp hx (P.proj p θ (m 0))
        exact h.trans (congrArg (fun Y => (P.optics hχ hψ).D (functionIn χ ψ f)
          (coords χ p,ψ θ) Y) ((P.jet_chart hχ hψ hp hx hθ).proj (m 0)))⟩⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m =>
    congrArg (NormalSlab.diff J (fun q => f q θ) p) ((P.laws hp hθ).proj_proj (m 0))

/-- The radial field `bN` is jointly smooth. -/
theorem radial_joint : P.JointVector fun p θ => radial P θ p :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_radial hψ hθ⟩

/-- The projected derivative `D_{bN}F`. -/
def radialD (P : PositivePhase D G O) (F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) (θ : A) :
    (ℝ × E) [×r]→L[ℝ] ℝ := P.DP θ (fun q => F q θ) p (radial P θ p)

theorem radialD_screen {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    P.ScreenField (radialD P F) := hF.DP radial_joint

/-- The projected angular derivative at one angle is a smooth screen tensor. -/
theorem dang_tensor {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) (hθ : θ ∈ O)
    (ν : TangentSpace 𝓘(ℝ,G) θ) : P.ScreenTensor θ fun p => P.dang p (F p) θ ν where
  smooth := (Tensor.dang (T := F) (fun _ hθ' => hF.smooth.comp (chart_mem_maximalAtlas θ) hθ')
    (preferred_angle hθ) ν).regular (preferred_angle hθ)
  screen p hp := ContinuousMultilinearMap.ext fun m => by
    rw [PositivePhase.dang,pull_apply,pull_apply,pull_apply]
    exact congrArg _ (funext fun i => (P.laws hp hθ).proj_proj (m i))

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem ScreenField.const_smul {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (c : ℝ) : P.ScreenField fun p θ => c • F p θ where
  smooth := .of fun ψ hψ => ⟨fun χ _ q => c • tensorIn χ ψ F q,fun θ hθ =>
    ⟨fun χ hχ => (Patch.Smooth.const c).smul (hF.smooth χ hχ ψ hψ),fun χ hχ p hp hx => by
      rw [(hF.smooth.comp hψ hθ).value χ hχ p hp hx]
      rfl⟩⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m =>
    congrArg (c * ·) (DFunLike.congr_fun (hF.screen p hp θ hθ) m)

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem ScreenField.sub {F F' : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (hF' : P.ScreenField F') : P.ScreenField fun p θ => F p θ - F' p θ where
  smooth := .of fun ψ hψ => ⟨fun χ _ q => tensorIn χ ψ F q - tensorIn χ ψ F' q,fun θ hθ =>
    ⟨fun χ hχ => (hF.smooth χ hχ ψ hψ).sub (hF'.smooth χ hχ ψ hψ),fun χ hχ p hp hx => by
      rw [(hF.smooth.comp hψ hθ).value χ hχ p hp hx,(hF'.smooth.comp hψ hθ).value χ hχ p hp hx]
      rfl⟩⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => congrArg₂ (· - ·)
    (DFunLike.congr_fun (hF.screen p hp θ hθ) m) (DFunLike.congr_fun (hF'.screen p hp θ hθ) m)

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem ScreenField.zero : P.ScreenField fun _ _ => (0 : (ℝ × E) [×r]→L[ℝ] ℝ) where
  smooth := .of fun _ _ => ⟨fun _ _ _ => 0,fun _ _ =>
    ⟨fun _ _ => Patch.Smooth.const 0,fun _ _ _ _ _ => rfl⟩⟩
  screen _ _ _ _ := rfl

theorem ScreenTensor.zero (hθ : θ ∈ O) : P.ScreenTensor θ fun _ => (0 : (ℝ × E) [×r]→L[ℝ] ℝ) :=
  screen_tensor ScreenField.zero hθ

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The projected derivative is additive on smooth screen tensors. -/
theorem ScreenTensor.DP_sub {F F' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (h : P.ScreenTensor θ F)
    (h' : P.ScreenTensor θ F') (hp : p.1 ∈ J.carrier) (X : ℝ × E) :
    P.DP θ (fun q => F q - F' q) p X = P.DP θ F p X - P.DP θ F' p X := by
  have h₁ : D.covT p (fun q => AngularGeometry.pull (P.proj q θ) (F q - F' q)) =
      D.covT p fun q => F q - F' q := D.covT_congr (fun q hq => by
    ext m
    have e₁ := DFunLike.congr_fun (h.screen q hq) m
    have e₂ := DFunLike.congr_fun (h'.screen q hq) m
    exact congrArg₂ (· - ·) e₁ e₂) hp
  rw [PositivePhase.DP,PositivePhase.DP,PositivePhase.DP,h₁,D.covT_congr h.screen hp,
    D.covT_congr h'.screen hp,PhaseSlab.covT_sub D (mem_univ p) hp h.smooth.on h'.smooth.on]
  rfl

/-- The projected angular derivative is additive on smooth screen fields. -/
theorem ScreenField.dang_sub {F F' : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (hF' : P.ScreenField F') (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (ν : TangentSpace 𝓘(ℝ,G) θ) :
    P.dang p (fun θ => F p θ - F' p θ) θ ν = P.dang p (F p) θ ν - P.dang p (F' p) θ ν := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have h := hF.smooth.fibre hp hθ
  have h' := (ScreenField.const_smul hF' (-1)).smooth.fibre hp hθ
  have hs := hF.chart (preferred_atlas p) hψ
  have hs' := (ScreenField.const_smul hF' (-1)).chart (preferred_atlas p) hψ
  have hc : P.Fibre p θ (fun θ => F p θ - F' p θ) (fun q =>
      tensorIn (preferred p) (chartAt G θ) F q +
      tensorIn (preferred p) (chartAt G θ) (fun p θ => (-1:ℝ) • F' p θ) q) :=
    ⟨h.smooth.add h'.smooth,fun θ' hθ' => by
      rw [h.value θ' hθ',← h'.value θ' hθ']
      module⟩
  have he := LocalOptics.dang_add (Θ := G) ν hs hs' (mem_point (P := P) hp hθ)
  have h₁ : P.dang p (fun θ => F p θ - F' p θ) θ ν =
      P.dang p (F p) θ ν + P.dang p (fun θ => (-1:ℝ) • F' p θ) θ ν :=
    (hc.dang ν hp hθ).trans (he.trans (congrArg₂ (· + ·) (h.dang ν hp hθ).symm
      (h'.dang ν hp hθ).symm))
  rw [h₁,dang_const_smul hp hθ ν hF' (-1)]
  module

/-- The differential expression of the second block on screen fields consists of screen fields. -/
theorem blockExpr_screen {X : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ}
    {V : ℝ × M → A → (ℝ × E) [×1]→L[ℝ] ℝ} (hX : P.ScreenField X) (hV : P.ScreenField V) :
    P.ScreenField (fun p θ => (blockExpr P θ (fun q => X q θ) (fun q => V q θ) p).1) ∧
      P.ScreenField fun p θ => (blockExpr P θ (fun q => X q θ) (fun q => V q θ) p).2 := by
  constructor
  · have h := ScreenField.const_smul hV.nabla.stf (-√2)
    have he : (fun p θ => (blockExpr P θ (fun q => X q θ) (fun q => V q θ) p).1) =
        fun p θ => (-√2) • (P.jet p θ).stf (P.nabla θ (fun q => V q θ) p) := by
      funext p θ
      change √2 • -(P.jet p θ).stf (P.nabla θ (fun q => V q θ) p) = _
      module
    rw [he]
    exact h
  · exact ScreenField.const_smul (hX.nabla.contract 0 0) √2

/-! ### Algebra of the differentiated equation -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem components_sub {a e c : ((ℝ × V) [×2]→L[ℝ] ℝ) × ((ℝ × V) [×1]→L[ℝ] ℝ)}
    (h : a - e = c) : e.1 = a.1 - c.1 ∧ e.2 = a.2 - c.2 := by
  subst h
  exact ⟨(sub_sub_cancel _ _).symm,(sub_sub_cancel _ _).symm⟩

end Algebra

end Curvature.Optical.MassiveShear
