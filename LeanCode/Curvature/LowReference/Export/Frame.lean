import Curvature.Connection.Connection.Lowered
import Curvature.LowReference.Export.Clock
import Curvature.Measure.Coarea.NullTransport.Derivative

/-!
# The frame of an export

For definition `st:fd180-6:export`. The signs are `s₀ = q`, `s_i = 1`, and `Q = diag(q,1,1,1)`. The
frame `e_μ^q = s_μ e_μ` is an adapted Lorentz frame for the signed clock, since `e₀^q = qT`. Its
spatial vectors are the old ones in the listed order. Its connection matrices are
`A_μ^q = s_μ Q A_μ Q`, so the Coulomb condition is the old one.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Export

open Connection (D Mat Setting Skew lower rot word)
open Harmonic (X)
open Registration (Change)
open Registration.UnitTime (sign)
open Temporal (Leaf)

local notation "A₄" => 𝓡∂ 4

section Signs

variable (b : Bool)

/-- The signs `s₀ = q` and `s_i = 1`. -/
def frameSign (μ : Fin 4) : ℝ := if μ = 0 then sign b else 1

@[simp] theorem frameSign_zero : frameSign b 0 = sign b := rfl

@[simp] theorem frameSign_succ (i : Fin 3) : frameSign b i.succ = 1 := if_neg (Fin.succ_ne_zero i)

theorem frameSign_square (μ : Fin 4) : frameSign b μ * frameSign b μ = 1 := by
  cases μ using Fin.cases with
  | zero => exact sign_square b
  | succ i => rw [frameSign_succ,one_mul]

theorem frameSign_ne (μ : Fin 4) : frameSign b μ ≠ 0 :=
  left_ne_zero_of_mul_eq_one (frameSign_square b μ)

/-- The matrix `Q = diag(q,1,1,1)`. -/
def flip : Mat := Matrix.diagonal (frameSign b)

theorem flip_square : flip b * flip b = 1 := by
  rw [flip,Matrix.diagonal_mul_diagonal]
  simp_rw [frameSign_square]
  exact Matrix.diagonal_one

theorem flip_entry (U : Mat) (α β : Fin 4) :
    (flip b * U * flip b) α β = frameSign b α * frameSign b β * U α β := by
  rw [flip,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

/-- Q commutes with the metric matrix. -/
theorem flip_lorentz : flip b * WeylArray.lorentz = WeylArray.lorentz * flip b := by
  rw [flip,WeylArray.lorentz,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp_rw [mul_comm]

theorem flip_lower (U : Mat) : lower (flip b * U * flip b) = flip b * lower U * flip b := by
  ext α β
  rw [flip_entry]
  change Connection.sign α * (flip b * U * flip b) α β = _ * (Connection.sign α * U α β)
  rw [flip_entry]
  ring

theorem flip_skew {U : Mat} (h : Skew U) : Skew (flip b * U * flip b) := by
  intro α β
  rw [flip_lower,flip_entry,flip_entry,h α β]
  ring

theorem flip_rot (U : Mat) : rot (flip b * U * flip b) = rot U := by
  ext i j
  refine (flip_entry b U i.succ j.succ).trans ?_
  rw [frameSign_succ,frameSign_succ,one_mul,one_mul]
  rfl

theorem frameSign_mul (α β : Fin 4) :
    frameSign b α * frameSign b β = 1 ∨ frameSign b α * frameSign b β = -1 :=
  mul_self_eq_one_iff.mp (by
    rw [mul_mul_mul_comm,frameSign_square,frameSign_square,one_mul])

/-- All ordered words of derivatives commute with the conjugation by Q. -/
theorem flip_word {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    (L : List (∀ p : M, TangentSpace I p)) (U : M → Mat) (p : M) :
    word I L (fun q => flip b * U q * flip b) p = flip b * word I L U p * flip b := by
  ext α β
  rw [flip_entry]
  rcases frameSign_mul b α β with h | h
  · rw [h,one_mul]
    refine (Connection.word_neg L (V := -U) (k := α) (l := β) (fun q => ?_) p).trans ?_
    · rw [flip_entry,h,one_mul,Pi.neg_apply,Matrix.neg_apply,neg_neg]
    · rw [Connection.word_neg L (U := -U) (V := U) (k := α) (l := β) (fun _ => rfl) p,neg_neg]
  · rw [h,neg_one_mul]
    exact Connection.word_neg L (fun q => by rw [flip_entry,h,neg_one_mul]) p

end Signs

section Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t t' : M → ℝ}
    {C : Setting I g t} {C' : Setting I g t'} {s : Fin 4 → ℝ}

/-- Constant signs multiply the entries of the connection form of a frame by `s_α s_β`. -/
theorem form_sign (h : ∀ μ p, C'.e μ p = s μ • C.e μ p) (p : M) (v : TangentSpace I p)
    (α β : Fin 4) : C'.Aform p v α β = s α * s β * C.Aform p v α β := by
  have he : C'.e β = fun q => (fun _ : M => s β) q • C.e β q := funext (h β)
  have hz : mvfderiv I (fun _ : M => s β) p v = 0 := by
    rw [mvfderiv_const]
    rfl
  have hd : C.metric.vectorDerivative (fun q => (fun _ : M => s β) q • C.e β q) p v =
      s β • C.metric.vectorDerivative (C.e β) p v := by
    refine (Coarea.connection_smul C.metric.toSmoothMetric (SmoothScalar.constant (s β))
      (C.smooth β) p v).trans ?_
    rw [hz,zero_smul,zero_add]
    rfl
  rw [C'.Aform_entry,C.Aform_entry,h α p,he]
  refine (congrArg (Connection.sign α * g p · (s α • C.e α p)) hd).trans ?_
  rw [map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  ring

/-- `(A_μ')^α_β = s_μ s_α s_β (A_μ)^α_β`. -/
theorem connection_sign (h : ∀ μ p, C'.e μ p = s μ • C.e μ p) (μ : Fin 4) (p : M)
    (α β : Fin 4) : C'.A μ p α β = s μ * s α * s β * C.A μ p α β := by
  change C'.Aform p (C'.e μ p) α β = _ * C.Aform p (C.e μ p) α β
  rw [form_sign h,h μ p,map_smul,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The curvature entries are multiplied by the signs of the four slots. -/
theorem curvature_sign (h : ∀ μ p, C'.e μ p = s μ • C.e μ p) (μ ν : Fin 4) (p : M)
    (α β : Fin 4) : C'.F μ ν p α β = s μ * s ν * s α * s β * C.F μ ν p α β := by
  change C'.Fform p (C'.e μ p) (C'.e ν p) α β = _ * C.Fform p (C.e μ p) (C.e ν p) α β
  rw [C'.Fform_entry,C.Fform_entry,h μ p,h ν p,h α p,h β p]
  have hl : C.metric.four p (s μ • C.e μ p) (s ν • C.e ν p) (s α • C.e α p) (s β • C.e β p) =
      s μ * (s ν * (s α * (s β * C.metric.four p (C.e μ p) (C.e ν p) (C.e α p) (C.e β p)))) := by
    simp only [SmoothMetric.lower_mixed,SmoothMetric.mixed,map_smul,_root_.smul_apply,
      smul_eq_mul]
    ring
  exact (congrArg (Connection.sign α * ·) hl).trans (by ring)

/-- If the spatial vectors are unchanged then so is the Coulomb condition. -/
theorem coulomb_sign (h : ∀ μ p, C'.e μ p = s μ • C.e μ p) (hs : ∀ i : Fin 3, s i.succ = 1) :
    C'.Coulomb ↔ C.Coulomb := by
  have he (i : Fin 3) : C'.e i.succ = C.e i.succ :=
    funext fun p => (h _ p).trans (by rw [hs,one_smul])
  have ha (i j l : Fin 3) (p : M) :
      lower (C'.A i.succ p) j.succ l.succ = lower (C.A i.succ p) j.succ l.succ := by
    change _ * C'.A i.succ p j.succ l.succ = _ * C.A i.succ p j.succ l.succ
    rw [connection_sign h,hs,hs,hs,one_mul,one_mul,one_mul]
  rw [C'.coulomb_lower,C.coulomb_lower]
  simp only [he,ha]

end Connection

section Frame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    {g : BilinearField (𝓡∂ 4) M}
    (frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) p)) (b : Bool)

/-- The frame `e_μ^q = s_μ e_μ`. -/
def signedFrame (p : M) : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) p) :=
  (frame p).unitsSMul fun μ => Units.mk0 (frameSign b μ) (frameSign_ne b μ)

theorem signedFrame_apply (p : M) (μ : Fin 4) :
    signedFrame frame b p μ = frameSign b μ • frame p μ := by
  rw [signedFrame,Basis.unitsSMul_apply]
  rfl

theorem signedFrame_spatial (p : M) (i : Fin 3) :
    signedFrame frame b p i.succ = frame p i.succ := by
  rw [signedFrame_apply,frameSign_succ,one_smul]

variable {frame}

theorem signedFrame_orthonormal
    (h : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0) (p : M) :
    Observer.LorentzFrame (g p).toBilinForm (signedFrame frame b p) 0 := by
  intro α β
  rw [signedFrame_apply,signedFrame_apply,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,
    smul_eq_mul,h p α β]
  by_cases he : α = β
  · subst he
    rw [if_pos rfl,← mul_assoc,frameSign_square,one_mul]
  · rw [if_neg he,mul_zero,mul_zero]

theorem signedFrame_smooth [IsManifold (𝓡∂ 4) ∞ M]
    (h : ∀ i, SmoothField A₄ (fun p => frame p i)) (i : Fin 4) :
    SmoothField A₄ (fun p => signedFrame frame b p i) := by
  have he : (fun p => signedFrame frame b p i) =
      (fun _ : M => frameSign b i) • fun p => frame p i :=
    funext fun p => signedFrame_apply frame b p i
  rw [he]
  exact Coarea.smooth_smul_field (SmoothScalar.constant _) (h i)

end Frame

end Curvature.LowReference.Export
