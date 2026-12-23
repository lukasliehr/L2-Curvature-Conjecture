import Curvature.Optical.MassiveShear.Differentiation.Domain
import Curvature.Optical.MassiveShear.Differentiation.ScreenRules
import Curvature.Optical.MassiveShear.Localized

/-!
# The components of the pairs `(T₂,-iT₁)` along a cut

For `st:a19-massive-shear:differentiation`. The second block maps the pair `(T₂,-iT₁)` of real
tensors to the pair `(-iR₂,R₁)`, where `(R₂,R₁)` is the real differential expression in `(T₂,T₁)`.
Pairs of the second kind determine their screen tensors.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (W₂ block₂ Covector)
open Sharp (X)
open Sharp.Frame (Word)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

theorem memLp_zero (μ : Measure X) {F : Type*} [NormedAddCommGroup F] :
    MemLp (fun _ : X => (0 : F)) 2 μ := MemLp.zero'

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-! ### Linearity of the components -/

theorem pair_add (U U' : (ℝ × Space) [×2]→L[ℝ] ℝ) (V V' : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.pair (U + U') (V + V') y = C.pair U V y + C.pair U' V' y := by
  change fibreOf (WithLp.toLp 2 fun w : Word 2 => (((U + U') fun i => C.E y (w i) : ℝ) : ℂ),
    WithLp.toLp 2 fun i => (((V + V') ![C.E y i] : ℝ) : ℂ)) =
      fibreOf (WithLp.toLp 2 fun w : Word 2 => ((U fun i => C.E y (w i) : ℝ) : ℂ),
        WithLp.toLp 2 fun i => ((V ![C.E y i] : ℝ) : ℂ)) +
      fibreOf (WithLp.toLp 2 fun w : Word 2 => ((U' fun i => C.E y (w i) : ℝ) : ℂ),
        WithLp.toLp 2 fun i => ((V' ![C.E y i] : ℝ) : ℂ))
  rw [← map_add]
  refine congrArg fibreOf (Prod.ext (PiLp.ext fun w => ?_) (PiLp.ext fun i => ?_))
  · exact Complex.ofReal_add _ _
  · exact Complex.ofReal_add _ _

theorem pair_neg (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.pair (-U) (-V) y = -C.pair U V y := by
  change fibreOf (WithLp.toLp 2 fun w : Word 2 => (((-U) fun i => C.E y (w i) : ℝ) : ℂ),
    WithLp.toLp 2 fun i => (((-V) ![C.E y i] : ℝ) : ℂ)) =
      -fibreOf (WithLp.toLp 2 fun w : Word 2 => ((U fun i => C.E y (w i) : ℝ) : ℂ),
        WithLp.toLp 2 fun i => ((V ![C.E y i] : ℝ) : ℂ))
  rw [← map_neg]
  refine congrArg fibreOf (Prod.ext (PiLp.ext fun w => ?_) (PiLp.ext fun i => ?_))
  · exact Complex.ofReal_neg _
  · exact Complex.ofReal_neg _

theorem pair_sub (U U' : (ℝ × Space) [×2]→L[ℝ] ℝ) (V V' : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.pair (U - U') (V - V') y = C.pair U V y - C.pair U' V' y := by
  rw [sub_eq_add_neg,sub_eq_add_neg,pair_add,pair_neg,← sub_eq_add_neg]

theorem pair_zero : C.pair 0 0 y = 0 := by
  have h := C.pair_sub y 0 0 0 0
  rwa [sub_self,sub_self,sub_self] at h

/-! ### The two kinds of pairs -/

/-- The components of the pair `(U,-iV)` of tensors at a point of the cut. -/
def skewPair (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : W₂ :=
  C.pair U 0 y - Complex.I • C.pair 0 V y

/-- The components of the pair `(-iU,V)` of tensors at a point of the cut. -/
def imagePair (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : W₂ :=
  C.pair 0 V y - Complex.I • C.pair U 0 y

theorem imagePair_sub (U U' : (ℝ × Space) [×2]→L[ℝ] ℝ) (V V' : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.imagePair (U - U') (V - V') y = C.imagePair U V y - C.imagePair U' V' y := by
  have h₁ := C.pair_sub y 0 0 V V'
  have h₂ := C.pair_sub y U U' 0 0
  rw [sub_zero] at h₁ h₂
  rw [imagePair,imagePair,imagePair,h₁,h₂,smul_sub]
  abel

theorem imagePair_add (U U' : (ℝ × Space) [×2]→L[ℝ] ℝ) (V V' : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.imagePair (U + U') (V + V') y = C.imagePair U V y + C.imagePair U' V' y := by
  have h₁ := C.pair_add y 0 0 V V'
  have h₂ := C.pair_add y U U' 0 0
  rw [add_zero] at h₁ h₂
  rw [imagePair,imagePair,imagePair,h₁,h₂,smul_add]
  abel

/-- Multiplication by `i` maps the pairs `(U,-iV)` to the pairs `(-iU',V)` with `U' = -U`. -/
theorem smul_skewPair (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    Complex.I • C.skewPair U V y = C.imagePair (-U) V y := by
  have h₂ := C.pair_neg y U 0
  rw [neg_zero] at h₂
  rw [skewPair,imagePair,h₂,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,smul_neg]
  abel

/-- Pairs `(-iU,V)` of screen tensors with `U` symmetric and trace-free are determined by their
components. -/
theorem imagePair_injective {U U' : (ℝ × Space) [×2]→L[ℝ] ℝ} {V V' : (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hU : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
    (hU' : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U' = U')
    (hs : (G.phase.jet (C.Φ y) θ).stf U = U) (hs' : (G.phase.jet (C.Φ y) θ).stf U' = U')
    (hV : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) V = V)
    (hV' : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) V' = V')
    (h : C.imagePair U V y = C.imagePair U' V' y) : U = U' ∧ V = V' := by
  have h₀ (i j : Fin 2) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
      (C.pair 0 V y).ofLp.1.val ![i,j] = 0 := by
    change Massive.stfProject ℂ (WithLp.toLp 2 fun w : Word 2 =>
      (((0 : (ℝ × Space) [×2]→L[ℝ] ℝ) fun i => C.E y (w i) : ℝ) : ℂ)) ![i,j] = 0
    rw [Massive.stfProject_apply]
    simp
  have h₁ {U : (ℝ × Space) [×2]→L[ℝ] ℝ} {V : (ℝ × Space) [×1]→L[ℝ] ℝ}
      (hU : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
      (hs : (G.phase.jet (C.Φ y) θ).stf U = U) (i j : Fin 2) :
      (C.imagePair U V y).ofLp.1.val ![i,j] = -Complex.I * (U ![C.E y i,C.E y j] : ℂ) := by
    change (C.pair 0 V y).ofLp.1.val ![i,j] - Complex.I * (C.pair U 0 y).ofLp.1.val ![i,j] = _
    rw [h₀,C.pair_tensor y hU hs,zero_sub,neg_mul]
  have h₂ (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) (i : Fin 2) :
      (C.imagePair U V y).ofLp.2 i = (V ![C.E y i] : ℂ) := by
    change (C.pair 0 V y).ofLp.2 i - Complex.I * (C.pair U 0 y).ofLp.2 i = _
    rw [C.pair_covector,C.pair_covector]
    simp
  have hc := C.screenPair y
  refine ⟨screen_ext C.time (mem_univ θ) hc hU hU' fun w => ?_,
    screen_ext C.time (mem_univ θ) hc hV hV' fun w => ?_⟩
  · have hw : (fun i => C.E y (w i)) = ![C.E y (w 0),C.E y (w 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    have h₃ := (h₁ (V := V) hU hs (w 0) (w 1)).symm.trans ((congrArg
      (fun c : W₂ => c.ofLp.1.val ![w 0,w 1]) h).trans (h₁ (V := V') hU' hs' (w 0) (w 1)))
    exact Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h₃)
  · rw [word_eta (C.E y) w]
    exact Complex.ofReal_injective ((h₂ U V (w 0)).symm.trans ((congrArg
      (fun c : W₂ => c.ofLp.2 (w 0)) h).trans (h₂ U' V' (w 0))))

/-! ### The block on pairs of tensor fields -/

variable {T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The components along the cut of the pair `(T₂,-iT₁)` of tensor fields at one angle. -/
def skew (T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : W₂ :=
  C.skewPair (T₂ (C.Φ y)) (T₁ (C.Φ y)) y

theorem skew_eq : C.skew T₂ T₁ =
    C.tensors T₂ (fun _ => 0) - Complex.I • C.tensors (fun _ => 0) T₁ := rfl

theorem DP_zero {r : ℕ} (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) (Y : ℝ × Space) :
    G.phase.DP θ (fun _ => (0 : (ℝ × Space) [×r]→L[ℝ] ℝ)) p Y = 0 := by
  have h := ScreenTensor.DP_sub (P := G.phase) (θ := θ) (p := p) (r := r)
    (ScreenTensor.zero (mem_univ θ)) (ScreenTensor.zero (mem_univ θ)) hp Y
  simp only [sub_self] at h
  exact h

theorem nabla_zero {r : ℕ} (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
    G.phase.nabla θ (fun _ => (0 : (ℝ × Space) [×r]→L[ℝ] ℝ)) p = 0 := by
  ext m
  rw [AngularGeometry.PositivePhase.nabla_apply,DP_zero p hp]
  rfl

/-- The block of the pair `(T₂,-iT₁)` is the pair `(-iR₂,R₁)` with the real differential expression
`(R₂,R₁)` in `(T₂,T₁)`. -/
theorem expr_skew (hT₂ : G.phase.ScreenTensor θ T₂) (hT₁ : G.phase.ScreenTensor θ T₁)
    (hs : ∀ y, (G.phase.jet (C.Φ y) θ).stf (T₂ (C.Φ y)) = T₂ (C.Φ y)) :
    block₂.expr C.L (C.skew T₂ T₁) y = C.imagePair (blockExpr G.phase θ T₂ T₁ (C.Φ y)).1
      (blockExpr G.phase θ T₂ T₁ (C.Φ y)).2 y := by
  have z₂ : G.phase.ScreenTensor θ fun _ => (0 : (ℝ × Space) [×2]→L[ℝ] ℝ) :=
    ScreenTensor.zero (mem_univ θ)
  have z₁ : G.phase.ScreenTensor θ fun _ => (0 : (ℝ × Space) [×1]→L[ℝ] ℝ) :=
    ScreenTensor.zero (mem_univ θ)
  have hz (y : X) : (G.phase.jet (C.Φ y) θ).stf (0 : (ℝ × Space) [×2]→L[ℝ] ℝ) = 0 := by
    simpa using AngularGeometry.Jet.stf_sub (j := G.phase.jet (C.Φ y) θ) 0 0
  have h₁ := C.tensors_smooth hT₂ z₁
  have h₂ := C.tensors_smooth z₂ hT₁
  have h₃ : ContDiff ℝ ∞ ((-Complex.I) • C.tensors (fun _ => 0) T₁) := h₂.const_smul (-Complex.I)
  have he : C.skew T₂ T₁ = C.tensors T₂ (fun _ => 0) +
      (-Complex.I) • C.tensors (fun _ => 0) T₁ := by
    rw [skew_eq,neg_smul,sub_eq_add_neg]
  have e₁ := C.expr_tensors y hT₂ z₁ hs
  have e₂ := C.expr_tensors y z₂ hT₁ hz
  have b₁ : blockExpr G.phase θ T₂ (fun _ => 0) (C.Φ y) =
      (0,(blockExpr G.phase θ T₂ T₁ (C.Φ y)).2) := by
    refine Prod.ext ?_ rfl
    change √2 • -(G.phase.jet (C.Φ y) θ).stf (G.phase.nabla θ (fun _ => 0) (C.Φ y)) = 0
    rw [nabla_zero _ C.time,hz,neg_zero,smul_zero]
  have b₂ : blockExpr G.phase θ (fun _ => 0) T₁ (C.Φ y) =
      ((blockExpr G.phase θ T₂ T₁ (C.Φ y)).1,0) := by
    refine Prod.ext rfl ?_
    change √2 • G.slab.contract (C.Φ y) 0 0 (G.phase.nabla θ (fun _ => 0) (C.Φ y)) = 0
    rw [nabla_zero _ C.time,AngularGeometry.NormalSlab.contract,map_zero,smul_zero]
  rw [b₁] at e₁
  rw [b₂] at e₂
  rw [he,block_expr_add C.L h₁ h₃,block_expr_smul C.L h₂,Pi.add_apply,Pi.smul_apply,e₁,e₂,imagePair,
    neg_smul,← sub_eq_add_neg]

/-- The shifted block of the pair `(T₂,-iT₁)`. -/
theorem shifted_skew (hT₂ : G.phase.ScreenTensor θ T₂) (hT₁ : G.phase.ScreenTensor θ T₁)
    (hs : ∀ y, (G.phase.jet (C.Φ y) θ).stf (T₂ (C.Φ y)) = T₂ (C.Φ y)) :
    shifted C.L (C.skew T₂ T₁) y =
      C.imagePair ((blockExpr G.phase θ T₂ T₁ (C.Φ y)).1 - T₂ (C.Φ y))
        ((blockExpr G.phase θ T₂ T₁ (C.Φ y)).2 + T₁ (C.Φ y)) y := by
  rw [shifted,C.expr_skew y hT₂ hT₁ hs,skew,smul_skewPair,← imagePair_add,← sub_eq_add_neg]

/-! ### Square integrable screen tensors -/

/-- A smooth screen tensor at one angle which is square integrable on a cut together with its
projected derivative along the slice. -/
structure Square {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : Prop where
  tensor : G.phase.ScreenTensor θ T
  value : MemLp (fun y => T (C.Φ y)) 2 C.L.area
  slope : ∃ L : X → Space →L[ℝ] (ℝ × Space) [×r]→L[ℝ] ℝ,
    (∀ y w, G.phase.DP θ T (C.Φ y) (0,w) = L y w) ∧ MemLp L 2 C.L.area

theorem Square.zero {r : ℕ} : C.Square fun _ => (0 : (ℝ × Space) [×r]→L[ℝ] ℝ) where
  tensor := ScreenTensor.zero (mem_univ θ)
  value := memLp_zero C.L.area
  slope := by
    refine ⟨fun _ => 0,fun y w => ?_,
      memLp_zero (F := Space →L[ℝ] (ℝ × Space) [×r]→L[ℝ] ℝ) C.L.area⟩
    rw [zero_apply]
    exact DP_zero _ C.time _

end Sheet

section Domain

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) {v : ℝ} {θ : Sphere} {t : Time S}
    {T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The pair `(T₂,-iT₁)` of square integrable screen tensors with square integrable derivatives
belongs to the domain of the block. -/
theorem Prepared.inDomain_skew (h₂ : (D.sheet v θ t).Square T₂) (h₁ : (D.sheet v θ t).Square T₁)
    (hs : ∀ y, (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf (T₂ ((D.sheet v θ t).Φ y)) =
      T₂ ((D.sheet v θ t).Φ y)) : D.InDomain v θ t ((D.sheet v θ t).skew T₂ T₁) := by
  obtain ⟨L₂,e₂,n₂⟩ := h₂.slope
  obtain ⟨L₁,e₁,n₁⟩ := h₁.slope
  have z₂ := Sheet.Square.zero (D.sheet v θ t) (r := 2)
  have z₁ := Sheet.Square.zero (D.sheet v θ t) (r := 1)
  obtain ⟨M₂,f₂,o₂⟩ := z₂.slope
  obtain ⟨M₁,f₁,o₁⟩ := z₁.slope
  have hz (y : X) :
      (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf (0 : (ℝ × Space) [×2]→L[ℝ] ℝ) = 0 := by
    simpa using AngularGeometry.Jet.stf_sub (j := D.phase.jet ((D.sheet v θ t).Φ y) θ) 0 0
  have h₃ := D.inDomain_tensors v θ t h₂.tensor z₁.tensor hs e₂ f₁ h₂.value z₁.value n₂ o₁
  have h₄ := D.inDomain_tensors v θ t z₂.tensor h₁.tensor hz f₂ e₁ z₂.value h₁.value o₂ n₁
  rw [Sheet.skew_eq]
  exact h₃.sub (h₄.smul Complex.I)

end Domain

end Curvature.Optical.MassiveShear
