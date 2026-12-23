import Curvature.Optical.MassiveShear.Differentiation.Carry
import Curvature.Optical.MassiveShear.Differentiation.Passage

/-!
# The second block under an isometry of framed planes

For `st:a19-massive-shear:differentiation`. Components are carried from one chart of a cut to
another by the isometry of the plane metrics and the orthogonal matrix between the frames. The
covariant gradient and the expression of the block are carried to those of the other chart, also
when the frames have opposite orientations.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Massive (Coordinates Covector Plane W₂ block₂ contract₂ grad₂_tensor grad₂_covector
  tensorGrad covectorGrad action_two stf)
open Sharp (X)
open Sharp.Frame (Word)
open Sobolev (Gradient)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

section Entries

variable {u : X → W₂} {x : X}

/-- An entry of the derivative of the tensor component. -/
theorem tensor_entry (hu : DifferentiableAt ℝ u x) (v : X) (a c : Fin 2) :
    fderiv ℝ (fun z => (u z).ofLp.1.val) x v ![a,c] =
      fderiv ℝ (fun z => (u z).ofLp.1.val ![a,c]) x v := by
  let L₂ : W₂ →L[ℝ] Hodge.Components ℂ 2 :=
    ((stf ℂ).subtypeL.comp (WithLp.fstL 2 ℂ _ _)).restrictScalars ℝ
  let e : Hodge.Components ℂ 2 →L[ℝ] ℂ := (EuclideanSpace.proj ![a,c] :
    Hodge.Components ℂ 2 →L[ℂ] ℂ).restrictScalars ℝ
  have hL : DifferentiableAt ℝ L₂ (u x) := L₂.differentiableAt
  have hd : DifferentiableAt ℝ (fun z => L₂ (u z)) x := hL.comp x hu
  exact (DFunLike.congr_fun (e.hasFDerivAt.comp x hd.hasFDerivAt).fderiv v).symm

/-- An entry of the derivative of the covector component. -/
theorem covector_entry (hu : DifferentiableAt ℝ u x) (v : X) (a : Fin 2) :
    fderiv ℝ (fun z => (u z).ofLp.2) x v a = fderiv ℝ (fun z => (u z).ofLp.2 a) x v := by
  let L₁ : W₂ →L[ℝ] Covector := (WithLp.sndL 2 ℂ _ _).restrictScalars ℝ
  let e : Covector →L[ℝ] ℂ := (EuclideanSpace.proj a : Covector →L[ℂ] ℂ).restrictScalars ℝ
  have hL : DifferentiableAt ℝ L₁ (u x) := L₁.differentiableAt
  have hd : DifferentiableAt ℝ (fun z => L₁ (u z)) x := hL.comp x hu
  exact (DFunLike.congr_fun (e.hasFDerivAt.comp x hd.hasFDerivAt).fderiv v).symm

/-- The tensor entries of the gradient of the block. -/
theorem grad_tensor (L : Coordinates) (hu : DifferentiableAt ℝ u x) (i a c : Fin 2) :
    (block₂.grad L u x i).ofLp.1.val ![a,c] =
      fderiv ℝ (fun z => (u z).ofLp.1.val ![a,c]) x (L.e x i) -
        ((∑ k, L.omega x (L.e x i) k a • (u x).ofLp.1.val ![k,c]) +
          ∑ k, L.omega x (L.e x i) k c • (u x).ofLp.1.val ![a,k]) := by
  rw [grad₂_tensor L hu,tensorGrad,PiLp.sub_apply,action_two,tensor_entry hu]

/-- The covector entries of the gradient of the block. -/
theorem grad_covector (L : Coordinates) (hu : DifferentiableAt ℝ u x) (i a : Fin 2) :
    (block₂.grad L u x i).ofLp.2 a = fderiv ℝ (fun z => (u z).ofLp.2 a) x (L.e x i) -
      ∑ k, L.omega x (L.e x i) k a • (u x).ofLp.2 k := by
  rw [grad₂_covector L hu,covectorGrad,covector_entry hu]

end Entries

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {s : Set E}

set_option backward.isDefEq.respectTransparency false in
/-- The entries of a smooth function into the fibre are smooth. -/
theorem entry_contDiffOn {u : E → W₂} (hu : ContDiffOn ℝ n u s) :
    (∀ a c, ContDiffOn ℝ n (fun z => (u z).ofLp.1.val ![a,c]) s) ∧
      ∀ a, ContDiffOn ℝ n (fun z => (u z).ofLp.2 a) s := by
  let L₂ : W₂ →L[ℝ] Hodge.Components ℂ 2 :=
    ((stf ℂ).subtypeL.comp (WithLp.fstL 2 ℂ _ _)).restrictScalars ℝ
  let L₁ : W₂ →L[ℝ] Covector := (WithLp.sndL 2 ℂ _ _).restrictScalars ℝ
  refine ⟨fun a c => ?_,fun a => ?_⟩
  · let e : Hodge.Components ℂ 2 →L[ℝ] ℂ := (EuclideanSpace.proj ![a,c] :
      Hodge.Components ℂ 2 →L[ℂ] ℂ).restrictScalars ℝ
    have h₁ : ContDiff ℝ n L₂ := ContinuousLinearMap.contDiff (𝕜 := ℝ) L₂
    have h₂ : ContDiff ℝ n e := ContinuousLinearMap.contDiff (𝕜 := ℝ) e
    exact h₂.comp_contDiffOn (h₁.comp_contDiffOn hu)
  · let e : Covector →L[ℝ] ℂ := (EuclideanSpace.proj a : Covector →L[ℂ] ℂ).restrictScalars ℝ
    have h₁ : ContDiff ℝ n L₁ := ContinuousLinearMap.contDiff (𝕜 := ℝ) L₁
    have h₂ : ContDiff ℝ n e := ContinuousLinearMap.contDiff (𝕜 := ℝ) e
    exact h₂.comp_contDiffOn (h₁.comp_contDiffOn hu)

set_option backward.isDefEq.respectTransparency false in
/-- Smooth entries give a smooth function into the fibre. -/
theorem fibreOf_contDiffOn {f : Word 2 → E → ℂ} {g : Fin 2 → E → ℂ}
    (hf : ∀ w, ContDiffOn ℝ n (f w) s) (hg : ∀ i, ContDiffOn ℝ n (g i) s) :
    ContDiffOn ℝ n (fun z => fibreOf (WithLp.toLp 2 fun w => f w z,WithLp.toLp 2 fun i => g i z))
      s := by
  have h₅ : ContDiffOn ℝ n (fun y => (WithLp.toLp 2 fun w => f w y : Hodge.Components ℂ 2)) s :=
    (PiLp.contDiff_toLp).comp_contDiffOn (contDiffOn_pi.mpr hf)
  have h₆ : ContDiffOn ℝ n (fun y => (WithLp.toLp 2 fun i => g i y : Covector)) s :=
    (PiLp.contDiff_toLp).comp_contDiffOn (contDiffOn_pi.mpr hg)
  let A₁ : Hodge.Components ℂ 2 →L[ℝ] W₂ := (fibreOf.comp (.inl ℂ _ _)).restrictScalars ℝ
  let A₂ : Covector →L[ℝ] W₂ := (fibreOf.comp (.inr ℂ _ _)).restrictScalars ℝ
  have h₇ : ContDiff ℝ n A₁ := ContinuousLinearMap.contDiff (𝕜 := ℝ) A₁
  have h₈ : ContDiff ℝ n A₂ := ContinuousLinearMap.contDiff (𝕜 := ℝ) A₂
  refine ((h₇.comp_contDiffOn h₅).add (h₈.comp_contDiffOn h₆)).congr fun y _ => ?_
  change fibreOf _ = fibreOf (_,0) + fibreOf (0,_)
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

/-- The action of a smooth matrix on a smooth function. -/
theorem carry_contDiffOn {R : E → Fin 2 → Fin 2 → ℝ} {u : E → W₂}
    (hR : ∀ a j, ContDiffOn ℝ n (fun z => R z a j) s) (hu : ContDiffOn ℝ n u s) :
    ContDiffOn ℝ n (fun z => carry (R z) (u z)) s :=
  fibreOf_contDiffOn
    (fun w => ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hR a (w 0)).mul (hR b (w 1))).smul ((entry_contDiffOn hu).1 a b))
    fun i => ContDiffOn.sum fun a _ => (hR a i).smul ((entry_contDiffOn hu).2 a)

end Smooth

/-- The derivative of a double sum of products. -/
private theorem double_deriv {r s : Fin 2 → X → ℝ} {W : Fin 2 → Fin 2 → X → ℂ} {x : X}
    (hr : ∀ a, DifferentiableAt ℝ (r a) x) (hs : ∀ a, DifferentiableAt ℝ (s a) x)
    (hW : ∀ a b, DifferentiableAt ℝ (W a b) x) (v : X) :
    fderiv ℝ (fun z => ∑ a, ∑ b, (r a z * s b z) • W a b z) x v =
      ∑ a, ∑ b, ((r a x * s b x) • fderiv ℝ (W a b) x v +
        (r a x * fderiv ℝ (s b) x v + s b x * fderiv ℝ (r a) x v) • W a b x) := by
  have h : HasFDerivAt (fun z => ∑ a, ∑ b, (r a z * s b z) • W a b z) _ x :=
    HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
      ((hr a).hasFDerivAt.mul (hs b).hasFDerivAt).smul (hW a b).hasFDerivAt
  rw [h.fderiv]
  simp only [_root_.sum_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rfl

private theorem single_deriv {r : Fin 2 → X → ℝ} {W : Fin 2 → X → ℂ} {x : X}
    (hr : ∀ a, DifferentiableAt ℝ (r a) x) (hW : ∀ a, DifferentiableAt ℝ (W a) x) (v : X) :
    fderiv ℝ (fun z => ∑ a, r a z • W a z) x v =
      ∑ a, (r a x • fderiv ℝ (W a) x v + fderiv ℝ (r a) x v • W a x) := by
  have h : HasFDerivAt (fun z => ∑ a, r a z • W a z) _ x :=
    HasFDerivAt.fun_sum fun a _ => (hr a).hasFDerivAt.smul (hW a).hasFDerivAt
  rw [h.fderiv]
  simp only [_root_.sum_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]

namespace Passage

variable {L₁ L₂ : Plane} (m : Passage L₁ L₂) (x : X)

theorem frameMatrix : FrameMatrix (m.R x) := ⟨m.ortho x,m.ortho' x⟩

/-- Components in the second chart carried to the first one. -/
def pull (w : X → W₂) (x : X) : W₂ := carry (m.R x) (w (m.map x))

variable {w : X → W₂}

theorem pull_smooth (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (m.pull w) :=
  contDiffOn_univ.mp (carry_contDiffOn (fun a j => (m.R_smooth a j).contDiffOn)
    (hw.comp m.smooth).contDiffOn)

theorem pull_compact (hw : HasCompactSupport w) : HasCompactSupport (m.pull w) := by
  have h : HasCompactSupport (w ∘ m.map) := hw.comp_homeomorph m.map.toHomeomorph
  refine h.mono fun x hx h₀ => hx ?_
  have h₁ : w (m.map x) = 0 := h₀
  rw [pull,h₁,← norm_eq_zero,(m.frameMatrix x).carry_norm,norm_zero]

theorem pull_norm : ‖m.pull w x‖ = ‖w (m.map x)‖ := (m.frameMatrix x).carry_norm _

/-- The two transports are inverse to each other. -/
theorem symm_pull (w : X → W₂) : m.symm.pull (m.pull w) = w := by
  funext y
  have h₁ : m.symm.map y = m.map.symm y := rfl
  have h₂ : m.map (m.map.symm y) = y := m.map.apply_symm_apply y
  have h₃ : m.symm.R y = fun a b => m.R (m.map.symm y) b a := by
    funext a b
    have h := m.symm_R (m.map.symm y) a b
    rwa [h₂] at h
  rw [pull,pull,h₁,h₂,h₃,(m.frameMatrix _).carry_carry]

/-- The derivative of the matrix along the frame, in the frame of the second chart. -/
theorem R_frame (i b j : Fin 2) : fderiv ℝ (fun x => m.R x b j) x (L₁.e x i) =
    ∑ l, L₁.omega x (L₁.e x i) l j * m.R x b l -
      ∑ a, (∑ k, m.R x k i * L₂.omega (m.map x) (L₂.e (m.map x) k) b a) * m.R x a j := by
  rw [m.R_deriv,m.frame x i]
  simp only [omega_sum]

/-- The derivative of a composition along the frame. -/
theorem comp_frame {f : X → ℂ} (hf : DifferentiableAt ℝ f (m.map x)) (i : Fin 2) :
    fderiv ℝ (fun z => f (m.map z)) x (L₁.e x i) =
      ∑ k, m.R x k i • fderiv ℝ f (m.map x) (L₂.e (m.map x) k) := by
  have h : fderiv ℝ (fun z => f (m.map z)) x (L₁.e x i) =
      fderiv ℝ f (m.map x) (fderiv ℝ m.map x (L₁.e x i)) :=
    DFunLike.congr_fun (fderiv_comp x hf (m.smooth.differentiable (by simp) x)) _
  rw [h,m.frame x i,map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

/-- The covariant gradient of the block is carried to that of the other chart. -/
theorem grad_pull (hw : ContDiff ℝ ∞ w) (i : Fin 2) : block₂.grad L₁ (m.pull w) x i =
    ∑ c, m.R x c i • carry (m.R x) (block₂.grad L₂ w (m.map x) c) := by
  have hO := m.frameMatrix x
  have hd := (m.pull_smooth hw).differentiable (by simp) x
  have hw' := hw.differentiable (by simp) (m.map x)
  have hr (a j : Fin 2) := (m.R_smooth a j).differentiable (by simp) x
  have hW₂ (a b : Fin 2) : ContDiff ℝ ∞ fun z => (w z).ofLp.1.val ![a,b] :=
    contDiffOn_univ.mp ((entry_contDiffOn hw.contDiffOn).1 a b)
  have hW₁ (a : Fin 2) : ContDiff ℝ ∞ fun z => (w z).ofLp.2 a :=
    contDiffOn_univ.mp ((entry_contDiffOn hw.contDiffOn).2 a)
  have hc₂ (a b : Fin 2) : DifferentiableAt ℝ (fun z => (w (m.map z)).ofLp.1.val ![a,b]) x :=
    ((hW₂ a b).comp m.smooth).differentiable (by simp) x
  have hc₁ (a : Fin 2) : DifferentiableAt ℝ (fun z => (w (m.map z)).ofLp.2 a) x :=
    ((hW₁ a).comp m.smooth).differentiable (by simp) x
  have hs (a c : Fin 2) (v : X) : L₂.omega (m.map x) v a c = -L₂.omega (m.map x) v c a :=
    L₂.omega_skew _ _ _ _
  have h₀₀ (v : X) : L₂.omega (m.map x) v 0 0 = 0 := by linarith [hs 0 0 v]
  have h₁₁ (v : X) : L₂.omega (m.map x) v 1 1 = 0 := by linarith [hs 1 1 v]
  have h₀₁ (v : X) : L₂.omega (m.map x) v 0 1 = -L₂.omega (m.map x) v 1 0 := hs 0 1 v
  refine fibre_ext (fun j k => ?_) fun j => ?_
  · have s₁ : (∑ c, m.R x c i • carry (m.R x) (block₂.grad L₂ w (m.map x) c)).ofLp.1.val ![j,k] =
        ∑ c, m.R x c i • (carry (m.R x) (block₂.grad L₂ w (m.map x) c)).ofLp.1.val ![j,k] := by
      simp only [Fin.sum_univ_two]
      rfl
    have s₂ : (fun z => (m.pull w z).ofLp.1.val ![j,k]) = fun z => ∑ a, ∑ b,
        (m.R z a j * m.R z b k) • (w (m.map z)).ofLp.1.val ![a,b] :=
      funext fun z => (m.frameMatrix z).carry_tensor _ j k
    rw [s₁,grad_tensor _ hd,s₂,double_deriv (fun a => hr a j) (fun b => hr b k) hc₂]
    simp only [hO.carry_tensor,grad_tensor _ hw',pull]
    change ∑ a, ∑ b, ((m.R x a j * m.R x b k) • fderiv ℝ (fun z => (w (m.map z)).ofLp.1.val
      ![a,b]) x (L₁.e x i) + (m.R x a j * fderiv ℝ (fun z => m.R z b k) x (L₁.e x i) +
        m.R x b k * fderiv ℝ (fun z => m.R z a j) x (L₁.e x i)) •
          (w (m.map x)).ofLp.1.val ![a,b]) -
      ((∑ l, L₁.omega x (L₁.e x i) l j • ∑ a, ∑ b,
        (m.R x a l * m.R x b k) • (w (m.map x)).ofLp.1.val ![a,b]) +
          ∑ l, L₁.omega x (L₁.e x i) l k • ∑ a, ∑ b,
            (m.R x a j * m.R x b l) • (w (m.map x)).ofLp.1.val ![a,b]) =
      ∑ c, m.R x c i • ∑ a, ∑ b, (m.R x a j * m.R x b k) •
        (fderiv ℝ (fun z => (w z).ofLp.1.val ![a,b]) (m.map x) (L₂.e (m.map x) c) -
          ((∑ l, L₂.omega (m.map x) (L₂.e (m.map x) c) l a • (w (m.map x)).ofLp.1.val ![l,b]) +
            ∑ l, L₂.omega (m.map x) (L₂.e (m.map x) c) l b • (w (m.map x)).ofLp.1.val ![a,l]))
    simp only [m.R_frame,m.comp_frame x ((hW₂ _ _).differentiable (by simp) (m.map x))]
    simp only [Fin.sum_univ_two,h₀₀,h₁₁,h₀₁,Complex.real_smul]
    push_cast
    ring
  · have s₁ : (∑ c, m.R x c i • carry (m.R x) (block₂.grad L₂ w (m.map x) c)).ofLp.2 j =
        ∑ c, m.R x c i • (carry (m.R x) (block₂.grad L₂ w (m.map x) c)).ofLp.2 j := by
      simp only [Fin.sum_univ_two]
      rfl
    have s₂ : (fun z => (m.pull w z).ofLp.2 j) = fun z => ∑ a,
        m.R z a j • (w (m.map z)).ofLp.2 a := rfl
    rw [s₁,grad_covector _ hd,s₂,single_deriv (fun a => hr a j) hc₁]
    simp only [FrameMatrix.carry_covector,grad_covector _ hw',pull]
    change ∑ a, (m.R x a j • fderiv ℝ (fun z => (w (m.map z)).ofLp.2 a) x (L₁.e x i) +
        fderiv ℝ (fun z => m.R z a j) x (L₁.e x i) • (w (m.map x)).ofLp.2 a) -
      ∑ l, L₁.omega x (L₁.e x i) l j • ∑ a, m.R x a l • (w (m.map x)).ofLp.2 a =
      ∑ c, m.R x c i • ∑ a, m.R x a j •
        (fderiv ℝ (fun z => (w z).ofLp.2 a) (m.map x) (L₂.e (m.map x) c) -
          ∑ l, L₂.omega (m.map x) (L₂.e (m.map x) c) l a • (w (m.map x)).ofLp.2 l)
    simp only [m.R_frame,m.comp_frame x ((hW₁ _).differentiable (by simp) (m.map x))]
    simp only [Fin.sum_univ_two,h₀₀,h₁₁,h₀₁,Complex.real_smul]
    push_cast
    ring

/-- The expression of the block is carried to that of the other chart. -/
theorem expr_pull (hw : ContDiff ℝ ∞ w) :
    block₂.expr L₁ (m.pull w) x = carry (m.R x) (block₂.expr L₂ w (m.map x)) := by
  have h : block₂.grad L₁ (m.pull w) x = WithLp.toLp 2 fun i =>
      ∑ c, m.R x c i • carry (m.R x) (block₂.grad L₂ w (m.map x) c) :=
    PiLp.ext fun i => m.grad_pull x hw i
  change contract₂ (block₂.grad L₁ (m.pull w) x) = _
  rw [h]
  exact (m.frameMatrix x).carry_contract _

theorem grad_pull_norm (hw : ContDiff ℝ ∞ w) :
    ‖block₂.grad L₁ (m.pull w) x‖ = ‖block₂.grad L₂ w (m.map x)‖ := by
  have h : block₂.grad L₁ (m.pull w) x = WithLp.toLp 2 fun i =>
      ∑ c, m.R x c i • carry (m.R x) (block₂.grad L₂ w (m.map x) c) :=
    PiLp.ext fun i => m.grad_pull x hw i
  rw [h]
  exact (m.frameMatrix x).gradient_norm _

end Passage

end Curvature.Optical.MassiveShear
