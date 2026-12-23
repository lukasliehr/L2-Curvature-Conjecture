import Curvature.Optical.MassiveShear.TraceFree
import Curvature.Optical.MassiveShear.NormalBounds

/-!
# Contractions and trace-free parts on the slab

For the block statement of `st:a19-massive-shear:commutators`. The chart rules of `ContractRule` and
`TraceFree` give the commutation of the projected derivatives with the screen trace and with the
symmetric trace-free part for jointly smooth screen tensors.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open ClosedData (coords)
open Bel.Null (Index)

namespace Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {j j' : Jet V} {A : V →L[ℝ] V} {r : ℕ} {ι : Type*} [Fintype ι] {e : ι → V}

/-- The screen contraction is transported by a map of one-jets. -/
theorem Related.contr (h : Related A j j') (hj : j.Laws) (hj' : j'.Laws)
    (hA : Function.Surjective A) (he : ∀ X, j.proj X = ∑ a, j.g X (e a) • e a)
    {T : V [×(r+2)]→L[ℝ] ℝ} (hT : pull j'.proj T = T) (i : Fin (r+2)) (k : Fin (r+1)) :
    AngularGeometry.contr j.g i k (pull A T) = pull A (AngularGeometry.contr j'.g i k T) := by
  ext m
  have he' (X : V) : j'.proj X = ∑ a, j'.g X (A (e a)) • A (e a) := by
    obtain ⟨Y,rfl⟩ := hA X
    rw [← h.proj,he,map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,h.g]
  have hi (X Y : V) (m : Fin r → V) : pairForm T i k m (j'.proj X) Y = pairForm T i k m X Y := by
    rw [pairForm_apply,pairForm_apply]
    have hc {m m' : Fin (r+2) → V} (hm : ∀ l, j'.proj (m l) = j'.proj (m' l)) : T m = T m' := by
      rw [← hT,pull_apply,pull_apply,funext hm]
    refine hc fun l => ?_
    refine Fin.succAboveCases i ?_ (fun l => ?_) l
    · rw [Fin.insertNth_apply_same,Fin.insertNth_apply_same]
      exact hj'.proj_proj X
    · rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
  have hp (X Y : V) : pairForm (pull A T) i k m X Y =
      pairForm T i k (fun l => A (m l)) (A X) (A Y) := by
    rw [pairForm_apply,pairForm_apply,pull_apply]
    refine congrArg T (funext fun l => ?_)
    refine Fin.succAboveCases i ?_ (fun l => ?_) l
    · simp only [Fin.insertNth_apply_same]
    · refine Fin.succAboveCases k ?_ (fun l => ?_) l <;>
        simp only [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  rw [pull_apply,contr_apply,contr_apply,trace_eq hj.invertible hj.symm he fun X Y => by
    rw [hp,hp,h.proj,hi],trace_eq hj'.invertible hj'.symm he' fun X Y => hi X Y _]
  exact Finset.sum_congr rfl fun a _ => hp _ _

/-- The symmetric trace-free part is transported by a map of one-jets. -/
theorem Related.stf (h : Related A j j') (hj : j.Laws) (hj' : j'.Laws)
    (hA : Function.Surjective A) (he : ∀ X, j.proj X = ∑ a, j.g X (e a) • e a)
    {T : V [×2]→L[ℝ] ℝ} (hT : pull j'.proj T = T) : j.stf (pull A T) = pull A (j'.stf T) := by
  have h₁ := h.contr hj hj' hA he hT 0 0
  have h₂ : two j.gamma = pull A (two j'.gamma) :=
    ContinuousMultilinearMap.ext fun m => h.gamma _ _
  have h₃ : AngularGeometry.contr j.g 0 0 (pull A T) ![] =
      AngularGeometry.contr j'.g 0 0 T ![] := by
    rw [h₁,pull_apply]
    exact congrArg _ (funext fun l => l.elim0)
  rw [Jet.stf,h₂,h₃,swap_pull]
  rfl

end Jet

theorem LocalOptics.DP_const_smul {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ}
    {r : ℕ} {F : V × Θ → V [×r]→L[ℝ] ℝ} (hF : P.Screen F) (hq : q ∈ P.R) (c : ℝ) (X : V) :
    P.DP (fun q => c • F q) q X = c • P.DP F q X := by
  have h : P.Screen (fun q => c • F q) := ⟨(Patch.Smooth.const c).smul hF.smooth,fun q hq => by
    conv_rhs => rw [← hF.bar_eq q hq]
    rfl⟩
  have h₁ := Patch.D_smul (.const c) hF.smooth hq X
  rw [Patch.D_const,zero_apply,zero_smul,zero_add] at h₁
  ext m
  rw [DP_eq h hq,DP_eq hF hq,smul_apply,pull_apply,pull_apply,LocalMetric.covT_apply,
    LocalMetric.covT_apply,LocalMetric.D,h₁]
  simp only [smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]

namespace PositivePhase

open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {ψ : OpenPartialHomeomorph A G} {p : ℝ × M} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-- The section derivative of a jointly smooth screen tensor. -/
theorem ScreenField.nabla {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    P.ScreenField (fun p θ => P.nabla θ (fun p => F p θ) p) where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => (hF.smooth.comp hψ hθ).nabla hθ⟩
  screen p hp θ hθ := by
    ext m
    have hh (X : ℝ × E) : P.proj p θ (P.proj p θ X) = P.proj p θ X := (P.laws hp hθ).proj_proj X
    rw [pull_apply,nabla_apply,nabla_apply,hh]
    exact congrArg (D.covT p _ _) (funext fun i => hh _)

/-- The projected derivative of a jointly smooth screen tensor. -/
theorem ScreenField.DP {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F)
    {X : ℝ × M → A → ℝ × E} (hX : P.JointVector X) :
    P.ScreenField (fun p θ => P.DP θ (fun p => F p θ) p (X p θ)) where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => (hF.smooth.comp hψ hθ).DP hθ (hX.comp hψ hθ)⟩
  screen p hp _ hθ := ContinuousMultilinearMap.ext fun m =>
    congrArg (D.covT p _ _) (funext fun i => (P.laws hp hθ).proj_proj (m i))

section Rules

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- An orthonormal frame of the screen, in the preferred chart. -/
theorem exists_pair : ∃ e : Index → ℝ × E, P.ScreenPair p θ e ∧
    (∀ X, P.proj p θ X = ∑ a, D.metric p X (e a) • e a) ∧ ∀ a, P.proj p θ (e a) = e a := by
  have hs := MassiveShear.somePair_pair (P := P) hp hθ
  exact ⟨_,hs,hs.proj hp hθ,hs.fix hp hθ⟩

end Rules

theorem Tensor.contract {F : ℝ × M → A → (ℝ × E) [×(r+2)]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) (hθ : θ ∈ ψ.source ∩ O) (i : Fin (r+2)) (k : Fin (r+1)) :
    P.Tensor hψ θ (fun p => D.contract p i k (F p θ))
      (fun χ hχ => (P.optics hχ hψ).contract i k (tensorIn χ ψ F)) where
  smooth χ hχ := (LocalOptics.screen_contract i k (hF.chart hχ hψ)).smooth
  value χ hχ p hp hx := by
    obtain ⟨e,-,he,-⟩ := exists_pair (P := P) hp hθ.2
    have hq := P.mem_chart hp hx hθ
    have hv := (hF.smooth.comp hψ hθ).value χ hχ p hp hx
    rw [hv]
    exact (P.jet_chart hχ hψ hp hx hθ).contr (P.laws hp hθ.2) (LocalOptics.laws hq)
      (fun X => ⟨_,frame_inverse hχ hx X⟩) he ((hF.chart hχ hψ).bar_eq _ hq) i k

theorem Tensor.stf {F : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) (hθ : θ ∈ ψ.source ∩ O) :
    P.Tensor hψ θ (fun p => (P.jet p θ).stf (F p θ))
      (fun χ hχ q => ((P.optics hχ hψ).jet q).stf (tensorIn χ ψ F q)) where
  smooth χ hχ := (hF.chart hχ hψ).stf.smooth
  value χ hχ p hp hx := by
    obtain ⟨e,-,he,-⟩ := exists_pair (P := P) hp hθ.2
    have hq := P.mem_chart hp hx hθ
    have hv := (hF.smooth.comp hψ hθ).value χ hχ p hp hx
    rw [hv]
    exact (P.jet_chart hχ hψ hp hx hθ).stf (P.laws hp hθ.2) (LocalOptics.laws hq)
      (fun X => ⟨_,frame_inverse hχ hx X⟩) he ((hF.chart hχ hψ).bar_eq _ hq)

theorem ScreenField.contract {F : ℝ × M → A → (ℝ × E) [×(r+2)]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (i : Fin (r+2)) (k : Fin (r+1)) : P.ScreenField (fun p θ => D.contract p i k (F p θ)) where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => Tensor.contract hF hψ hθ i k⟩
  screen p hp θ hθ := by
    have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
    have h := (LocalOptics.screen_contract i k (hF.chart (preferred_atlas p) hψ)).bar_eq _
      (mem_point (P := P) hp hθ)
    rw [(Tensor.contract hF hψ (preferred_angle hθ) i k).at hp,proj_at (P := P) hp hθ]
    exact h

theorem ScreenField.stf {F : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    P.ScreenField (fun p θ => (P.jet p θ).stf (F p θ)) where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => Tensor.stf hF hψ hθ⟩
  screen p hp θ hθ := by
    have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
    have h := (hF.chart (preferred_atlas p) hψ).stf.bar_eq _ (mem_point (P := P) hp hθ)
    have he := (Tensor.stf hF hψ (preferred_angle hθ)).at hp
    rw [he,proj_at (P := P) hp hθ]
    exact h

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

theorem DP_const_smul {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) (c : ℝ)
    (X : ℝ × E) : P.DP θ (fun p => c • F p θ) p X = c • P.DP θ (fun p => F p θ) p X := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have h := hF.smooth.comp hψ (preferred_angle hθ)
  have hs := hF.chart (preferred_atlas p) hψ
  have hq := mem_point (P := P) hp hθ
  have hc : P.Tensor hψ θ (fun p => c • F p θ) (fun χ _ q => c • tensorIn χ (chartAt G θ) F q) :=
    ⟨fun χ hχ => (Patch.Smooth.const c).smul (h.smooth χ hχ),fun χ hχ p hp hx => by
      rw [h.value χ hχ p hp hx]
      rfl⟩
  rw [hc.DP_at hp hθ,h.DP_at hp hθ]
  exact LocalOptics.DP_const_smul (Θ := G) hs hq c X

theorem dang_const_smul (ϑ : TangentSpace 𝓘(ℝ,G) θ) {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}
    (hF : P.ScreenField F) (c : ℝ) :
    P.dang p (fun θ => c • F p θ) θ ϑ = c • P.dang p (F p) θ ϑ := by
  have h := hF.smooth.fibre hp hθ
  have hs := hF.chart (preferred_atlas p) (chart_mem_maximalAtlas θ)
  have hc : P.Fibre p θ (fun θ => c • F p θ)
      (fun q => c • tensorIn (preferred p) (chartAt G θ) F q) :=
    ⟨(Patch.Smooth.const c).smul h.smooth,fun θ' hθ' => by rw [h.value θ' hθ']⟩
  rw [hc.dang ϑ hp hθ,h.dang ϑ hp hθ]
  have he := LocalOptics.dang_smul (Θ := G) ϑ (.const c) hs (mem_point (P := P) hp hθ)
  rw [Patch.dot_const,zero_smul,zero_add] at he
  exact he

/-- `D^P_X` commutes with the contraction of two slots of a screen tensor. -/
theorem DP_contract {F : ℝ × M → A → (ℝ × E) [×(r+2)]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (i : Fin (r+2)) (k : Fin (r+1)) (X : ℝ × E) :
    P.DP θ (fun p => D.contract p i k (F p θ)) p X =
      D.contract p i k (P.DP θ (fun p => F p θ) p X) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hθ' := preferred_angle (G := G) hθ
  obtain ⟨e,-,he,hf⟩ := exists_pair (P := P) hp hθ
  rw [proj_at (P := P) hp hθ,metric_at (P := P) hp hθ] at he
  rw [proj_at (P := P) hp hθ] at hf
  rw [(Tensor.contract hF hψ hθ' i k).DP_at hp hθ,(hF.smooth.comp hψ hθ').DP_at hp hθ,
    contract_at (P := P) hp hθ]
  exact LocalOptics.DP_contract (Θ := G) i k (hF.chart (preferred_atlas p) hψ)
    (mem_point hp hθ) he hf X

/-- `D^P_X` commutes with the symmetric trace-free part of a screen tensor. -/
theorem DP_stf {F : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ} (hF : P.ScreenField F) (X : ℝ × E) :
    P.DP θ (fun p => (P.jet p θ).stf (F p θ)) p X =
      (P.jet p θ).stf (P.DP θ (fun p => F p θ) p X) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hθ' := preferred_angle (G := G) hθ
  obtain ⟨e,-,he,hf⟩ := exists_pair (P := P) hp hθ
  rw [proj_at (P := P) hp hθ,metric_at (P := P) hp hθ] at he
  rw [proj_at (P := P) hp hθ] at hf
  rw [(Tensor.stf hF hψ hθ').DP_at hp hθ,(hF.smooth.comp hψ hθ').DP_at hp hθ,
    jet_at (P := P) hp hθ]
  exact LocalOptics.DP_stf (Θ := G) (hF.chart (preferred_atlas p) hψ) (mem_point hp hθ) he hf X

/-- `𝔡` commutes with the symmetric trace-free part of a screen tensor. -/
theorem dang_stf (ϑ : TangentSpace 𝓘(ℝ,G) θ) {F : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ}
    (hF : P.ScreenField F) : P.dang p (fun θ => (P.jet p θ).stf (F p θ)) θ ϑ =
      (P.jet p θ).stf (P.dang p (F p) θ ϑ) := by
  have h₁ := Fibre.of_tensor (T := fun p θ' => (P.jet p θ').stf (F p θ'))
    (fun θ' hθ' => Tensor.stf hF (chart_mem_maximalAtlas θ) hθ') hp hθ
  rw [h₁.dang ϑ hp hθ,(hF.smooth.fibre hp hθ).dang ϑ hp hθ,jet_at (P := P) hp hθ]
  exact LocalOptics.dang_stf (Θ := G) ϑ (hF.chart (preferred_atlas p) (chart_mem_maximalAtlas θ))
    (mem_point hp hθ)

end PositivePhase
end Curvature.Optical.AngularGeometry
