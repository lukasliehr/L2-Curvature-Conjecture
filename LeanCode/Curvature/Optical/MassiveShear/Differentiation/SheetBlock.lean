import Curvature.Optical.MassiveShear.BlockNorm
import Curvature.Optical.MassiveShear.Differentiation.Sheet
import Curvature.Optical.MassiveShear.ShearRow
import Curvature.Optical.MassiveShear.Split

/-!
# The second block in a chart of a cut

For `st:a19-massive-shear:differentiation`. The differential expression of the second block, applied
to the components of a pair of screen tensors in any chart of the cut with an orthonormal frame,
gives the components of the tensor expression `D(X,V)`. No chart or frame is preferred.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Angular (Sphere Space)
open Function (update)
open Massive (Covector W₂ block₂ stf stfProject stfProject_apply stfProject_fixed stfProject_mem
  tensorGrad covectorGrad grad₂_tensor grad₂_covector)
open Sharp (X)
open Sharp.Frame (Word)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-- The components of a pair of tensors in the frame of the chart, in the fibre `𝒱₂`. -/
def pair (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : W₂ :=
  WithLp.toLp 2 (⟨_,stfProject_mem ℂ (WithLp.toLp 2 fun w => (U fun i => C.E y (w i) : ℂ))⟩,
    WithLp.toLp 2 fun i => (V ![C.E y i] : ℂ))

variable {U : (ℝ × Space) [×2]→L[ℝ] ℝ} {V : (ℝ × Space) [×1]→L[ℝ] ℝ}

theorem pair_covector (i : Fin 2) : (C.pair U V y).ofLp.2 i = (V ![C.E y i] : ℂ) := rfl

/-- An element of the fibre is determined by the frame components. -/
theorem pair_ext {c : W₂} (h₁ : ∀ i j, c.ofLp.1.val ![i,j] = (U ![C.E y i,C.E y j] : ℂ))
    (h₂ : ∀ i, c.ofLp.2 i = (V ![C.E y i] : ℂ)) : c = C.pair U V y := by
  have h : (WithLp.toLp 2 fun w : Word 2 => (U fun i => C.E y (w i) : ℂ)) = c.ofLp.1.val := by
    apply PiLp.ext
    intro w
    have hw : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
    rw [hw,h₁]
    change ((U fun i => C.E y (![w 0,w 1] i) : ℝ) : ℂ) = _
    congr 2
    funext i
    fin_cases i <;> rfl
  refine (WithLp.ofLp_injective 2) (Prod.ext (Subtype.ext ?_) (PiLp.ext h₂))
  change c.ofLp.1.val = stfProject ℂ _
  rw [h]
  exact (stfProject_fixed ℂ c.ofLp.1.property).symm

theorem pair_tensor (hs : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
    (hU : (G.phase.jet (C.Φ y) θ).stf U = U) (i j : Fin 2) :
    (C.pair U V y).ofLp.1.val ![i,j] = (U ![C.E y i,C.E y j] : ℂ) := by
  have he (i j : Fin 2) : (U fun k => C.E y (![i,j] k)) = U ![C.E y i,C.E y j] := by
    congr 1
    funext k
    fin_cases k <;> rfl
  have h := stf_pair (P := G.phase) (p := C.Φ y) C.time (mem_univ θ) (C.screenPair y) hs i j
  rw [hU] at h
  change stfProject ℂ (WithLp.toLp 2 fun w => (U fun i => C.E y (w i) : ℂ)) ![i,j] = _
  rw [stfProject_apply,h]
  simp only [he]
  split_ifs <;> push_cast <;> rfl

variable {T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}
    {X₂ : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {X₁ : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The components along the chart of a pair of tensor fields at one angle. -/
def tensors (T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : W₂ :=
  C.pair (T₂ (C.Φ y)) (T₁ (C.Φ y)) y

/-- The components of a pair of screen fields along the chart. -/
def along₂ (X₂ : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (X₁ : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : W₂ :=
  C.pair (X₂ (C.Φ y) θ) (X₁ (C.Φ y) θ) y

theorem _root_.Curvature.Optical.MassiveShear.word_eta {A : Type*} (f : Fin 2 → A) (w : Word 1) :
    (fun i => f (w i)) = ![f (w 0)] := by
  funext i
  fin_cases i
  rfl

/-- The element of the fibre with given arrays, projected to the trace-free ones. -/
def _root_.Curvature.Optical.MassiveShear.fibreOf :
    (Hodge.Components ℂ 2 × Covector) →L[ℂ] W₂ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ (stf ℂ) Covector).symm :
    (stf ℂ × Covector) →L[ℂ] W₂).comp (((stfProject ℂ).codRestrict (stf ℂ)
      (stfProject_mem ℂ)).prodMap (.id ℂ Covector))

/-- The components of the pair before the projection to the trace-free arrays. -/
theorem tensors_eq : C.tensors T₂ T₁ = fun y => fibreOf
    (WithLp.toLp 2 fun w => (C.entry T₂ w y : ℂ),
      WithLp.toLp 2 fun i => (C.entry T₁ ![i] y : ℂ)) := by
  funext y
  refine congrArg (WithLp.toLp 2) (Prod.ext rfl (PiLp.ext fun i => ?_))
  change ((T₁ (C.Φ y) ![C.E y i] : ℝ) : ℂ) = ((T₁ (C.Φ y) fun j => C.E y (![i] j) : ℝ) : ℂ)
  rw [word_eta (C.E y) ![i]]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem tensors_smooth (h₂ : G.phase.ScreenTensor θ T₂) (h₁ : G.phase.ScreenTensor θ T₁) :
    ContDiff ℝ ∞ (C.tensors T₂ T₁) := by
  have h₃ (w : Word 2) : ContDiff ℝ ∞ fun y => (C.entry T₂ w y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (C.entry_smooth h₂ w)
  have h₄ (i : Fin 2) : ContDiff ℝ ∞ fun y => (C.entry T₁ ![i] y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (C.entry_smooth h₁ ![i])
  rw [tensors_eq]
  have h₅ : ContDiff ℝ ∞ fun y => (WithLp.toLp 2 fun w => (C.entry T₂ w y : ℂ) :
      Hodge.Components ℂ 2) := (PiLp.contDiff_toLp).comp (contDiff_pi.mpr h₃)
  have h₆ : ContDiff ℝ ∞ fun y => (WithLp.toLp 2 fun i => (C.entry T₁ ![i] y : ℂ) :
      Covector) := (PiLp.contDiff_toLp).comp (contDiff_pi.mpr h₄)
  let A₁ : Hodge.Components ℂ 2 →L[ℝ] W₂ := (fibreOf.comp (.inl ℂ _ _)).restrictScalars ℝ
  let A₂ : Covector →L[ℝ] W₂ := (fibreOf.comp (.inr ℂ _ _)).restrictScalars ℝ
  have h₇ : ContDiff ℝ ∞ A₁ := ContinuousLinearMap.contDiff (𝕜 := ℝ) A₁
  have h₈ : ContDiff ℝ ∞ A₂ := ContinuousLinearMap.contDiff (𝕜 := ℝ) A₂
  convert (h₇.comp h₅).add (h₈.comp h₆) using 2 with y
  change fibreOf _ = fibreOf (_,0) + fibreOf (0,_)
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

/-- The gradient of the block in the chart has the components of the screen derivatives. -/
theorem grad_tensors (hT₂ : G.phase.ScreenTensor θ T₂) (hT₁ : G.phase.ScreenTensor θ T₁)
    (hs : ∀ y, (G.phase.jet (C.Φ y) θ).stf (T₂ (C.Φ y)) = T₂ (C.Φ y)) (i : Fin 2) :
    (∀ a c, (block₂.grad C.L (C.tensors T₂ T₁) y i).ofLp.1.val ![a,c] =
      (G.phase.DP θ T₂ (C.Φ y) (C.E y i) ![C.E y a,C.E y c] : ℂ)) ∧
    ∀ a, (block₂.grad C.L (C.tensors T₂ T₁) y i).ofLp.2 a =
      (G.phase.DP θ T₁ (C.Φ y) (C.E y i) ![C.E y a] : ℂ) := by
  have hd := ((C.tensors_smooth hT₂ hT₁).differentiable (by simp)) y
  have hv (w : Word 2) (z : X) : (C.tensors T₂ T₁ z).ofLp.1.val w =
      (C.entry T₂ w z : ℂ) := by
    have hw : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
    rw [hw]
    refine (C.pair_tensor z (hT₂.screen (C.Φ z) C.time) (hs z) _ _).trans ?_
    rw [entry]
    congr 2
    funext k
    fin_cases k <;> rfl
  constructor
  · intro a c
    let L₂ : W₂ →L[ℝ] Hodge.Components ℂ 2 :=
      ((stf ℂ).subtypeL.comp (WithLp.fstL 2 ℂ _ _)).restrictScalars ℝ
    let e : Hodge.Components ℂ 2 →L[ℝ] ℂ := (EuclideanSpace.proj ![a,c] :
      Hodge.Components ℂ 2 →L[ℂ] ℂ).restrictScalars ℝ
    have hL : DifferentiableAt ℝ L₂ (C.tensors T₂ T₁ y) := L₂.differentiableAt
    have hd₂ : DifferentiableAt ℝ (fun z => L₂ (C.tensors T₂ T₁ z)) y := hL.comp y hd
    have h₃ : fderiv ℝ (fun z => (C.tensors T₂ T₁ z).ofLp.1.val) y (C.L.e y i) ![a,c] =
        (fderiv ℝ (C.entry T₂ ![a,c]) y (C.L.e y i) : ℂ) := by
      have h₄ := ((e.hasFDerivAt.comp y hd₂.hasFDerivAt)).fderiv
      have h₅ : e ∘ (fun z => L₂ (C.tensors T₂ T₁ z)) =
          fun z => (C.entry T₂ ![a,c] z : ℂ) := funext fun z => hv ![a,c] z
      rw [h₅] at h₄
      have h₆ := (Complex.ofRealCLM.hasFDerivAt.comp y (((C.entry_smooth hT₂ ![a,c]).differentiable
        (by simp)) y).hasFDerivAt).fderiv
      exact (DFunLike.congr_fun (h₄.symm.trans h₆) (C.L.e y i))
    rw [grad₂_tensor C.L hd,tensorGrad,PiLp.sub_apply,Hodge.Components.action_apply]
    refine (congrArg₂ (· - ·) h₃ rfl).trans ?_
    simp only [hv]
    rw [C.entry_deriv y hT₂]
    push_cast
    simp only [Complex.real_smul]
    refine (add_sub_cancel_right _ _).trans ?_
    rw [E,lift_apply]
    congr 2
    funext k
    fin_cases k <;> rfl
  · intro a
    let L₁ : W₂ →L[ℝ] Covector := (WithLp.sndL 2 ℂ _ _).restrictScalars ℝ
    let e : Covector →L[ℝ] ℂ := (EuclideanSpace.proj a : Covector →L[ℂ] ℂ).restrictScalars ℝ
    have hL : DifferentiableAt ℝ L₁ (C.tensors T₂ T₁ y) := L₁.differentiableAt
    have hd₁ : DifferentiableAt ℝ (fun z => L₁ (C.tensors T₂ T₁ z)) y := hL.comp y hd
    have hc (z : X) (a : Fin 2) : (C.tensors T₂ T₁ z).ofLp.2 a =
        (C.entry T₁ ![a] z : ℂ) := by
      change ((T₁ (C.Φ z) ![C.E z a] : ℝ) : ℂ) = ((T₁ (C.Φ z) fun j => C.E z (![a] j) : ℝ) : ℂ)
      rw [word_eta (C.E z) ![a]]
      rfl
    have h₃ : fderiv ℝ (fun z => (C.tensors T₂ T₁ z).ofLp.2) y (C.L.e y i) a =
        (fderiv ℝ (C.entry T₁ ![a]) y (C.L.e y i) : ℂ) := by
      have h₄ := ((e.hasFDerivAt.comp y hd₁.hasFDerivAt)).fderiv
      have h₅ : e ∘ (fun z => L₁ (C.tensors T₂ T₁ z)) =
          fun z => (C.entry T₁ ![a] z : ℂ) := funext fun z => hc z a
      rw [h₅] at h₄
      have h₆ := (Complex.ofRealCLM.hasFDerivAt.comp y (((C.entry_smooth hT₁ ![a]).differentiable
        (by simp)) y).hasFDerivAt).fderiv
      exact (DFunLike.congr_fun (h₄.symm.trans h₆) (C.L.e y i))
    rw [grad₂_covector C.L hd,covectorGrad]
    refine (congrArg₂ (· - ·) h₃ rfl).trans ?_
    simp only [hc]
    rw [C.entry_deriv y hT₁,Fin.sum_univ_one]
    have hu (k : Fin 2) : update ![a] 0 k = ![k] := by
      funext j
      fin_cases j
      simp
    simp only [hu]
    push_cast
    simp only [Complex.real_smul]
    refine (add_sub_cancel_right _ _).trans ?_
    rw [E,lift_apply,word_eta (C.E y) ![a]]
    rfl

/-- The block of the chart computes the tensor expression `D(X,V)` of the cut. -/
theorem expr_tensors (hT₂ : G.phase.ScreenTensor θ T₂) (hT₁ : G.phase.ScreenTensor θ T₁)
    (hs : ∀ y, (G.phase.jet (C.Φ y) θ).stf (T₂ (C.Φ y)) = T₂ (C.Φ y)) :
    block₂.expr C.L (C.tensors T₂ T₁) y = C.pair (blockExpr G.phase θ T₂ T₁ (C.Φ y)).1
      (blockExpr G.phase θ T₂ T₁ (C.Φ y)).2 y := by
  have h := C.screenPair y
  have hS {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) :
      AngularGeometry.pull (G.phase.proj (C.Φ y) θ) (G.phase.nabla θ T (C.Φ y)) =
        G.phase.nabla θ T (C.Φ y) :=
    ContinuousMultilinearMap.ext fun m => nabla_proj (p := C.Φ y) C.time (mem_univ θ) T m
  have hg (i : Fin 2) := C.grad_tensors y hT₂ hT₁ hs i
  obtain ⟨hA₂,hA₁⟩ := block_symbol (P := G.phase) (p := C.Φ y) C.time (mem_univ θ) h
    (hS T₂) (hS T₁) (g := block₂.grad C.L (C.tensors T₂ T₁) y)
    (fun i a c => ((hg i).1 a c).trans (by
      rw [PositivePhase.nabla_apply]
      change _ = ((G.phase.DP θ T₂ (C.Φ y) (G.phase.proj (C.Φ y) θ (C.E y i))
        ![C.E y a,C.E y c] : ℝ) : ℂ)
      rw [h.fix C.time (mem_univ θ)]))
    (fun i a => ((hg i).2 a).trans (by
      rw [PositivePhase.nabla_apply]
      change _ = ((G.phase.DP θ T₁ (C.Φ y) (G.phase.proj (C.Φ y) θ (C.E y i))
        ![C.E y a] : ℝ) : ℂ)
      rw [h.fix C.time (mem_univ θ)]))
  exact C.pair_ext y hA₂ hA₁

theorem along₂_eq : C.along₂ X₂ X₁ = C.tensors (fun p => X₂ p θ) (fun p => X₁ p θ) := rfl

theorem along₂_smooth (h₂ : G.phase.ScreenField X₂) (h₁ : G.phase.ScreenField X₁) :
    ContDiff ℝ ∞ (C.along₂ X₂ X₁) := by
  rw [along₂_eq]
  exact C.tensors_smooth (screen_tensor h₂ (mem_univ θ)) (screen_tensor h₁ (mem_univ θ))

theorem grad_along₂ (h₂ : G.phase.ScreenField X₂) (h₁ : G.phase.ScreenField X₁)
    (hs : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → (G.phase.jet p θ).stf (X₂ p θ) = X₂ p θ) (i : Fin 2) :
    (∀ a c, (block₂.grad C.L (C.along₂ X₂ X₁) y i).ofLp.1.val ![a,c] =
      (G.phase.DP θ (fun p => X₂ p θ) (C.Φ y) (C.E y i) ![C.E y a,C.E y c] : ℂ)) ∧
    ∀ a, (block₂.grad C.L (C.along₂ X₂ X₁) y i).ofLp.2 a =
      (G.phase.DP θ (fun p => X₁ p θ) (C.Φ y) (C.E y i) ![C.E y a] : ℂ) := by
  rw [along₂_eq]
  exact C.grad_tensors y (screen_tensor h₂ (mem_univ θ)) (screen_tensor h₁ (mem_univ θ))
    (fun z => hs (C.Φ z) C.time) i

theorem expr_along₂ (h₂ : G.phase.ScreenField X₂) (h₁ : G.phase.ScreenField X₁)
    (hs : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → (G.phase.jet p θ).stf (X₂ p θ) = X₂ p θ) :
    block₂.expr C.L (C.along₂ X₂ X₁) y =
      C.pair (blockExpr G.phase θ (fun p => X₂ p θ) (fun p => X₁ p θ) (C.Φ y)).1
        (blockExpr G.phase θ (fun p => X₂ p θ) (fun p => X₁ p θ) (C.Φ y)).2 y := by
  rw [along₂_eq]
  exact C.expr_tensors y (screen_tensor h₂ (mem_univ θ)) (screen_tensor h₁ (mem_univ θ))
    fun z => hs (C.Φ z) C.time

end Sheet

end Curvature.Optical.MassiveShear
