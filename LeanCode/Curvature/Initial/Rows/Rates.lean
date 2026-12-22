import Curvature.Initial.Rows.OwnSide

/-!
# Differentiating a first-order expression

Lemma `st:fd084-1:symbol-rows`. The chosen derivative is taken along
the second scaled vector. Values and derivatives are recorded on
the open set of separated normals. Equality there suffices for
substitution in a differentiated expression.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

def atPoint {E : Type} (f : Family E) (p : Point) := f p.toInput p.x

def rate (f : Family ℂ) : Value :=
  fun p => fderiv ℝ (f p.toInput) p.x (p.D.U₂ p.d p.x)

structure Moving (v : Family Ambient) : Prop where
  diff : ∀ p : Point, DifferentiableAt ℝ (v p.toInput) p.x
  value : V0 (atPoint v)
  change : V1 (covariant right v)

structure ConstantOrder (q : Family ℝ) : Prop where
  diff : ∀ p : Point, DifferentiableAt ℝ (q p.toInput) p.x
  value : Coeff (atPoint q)
  change : Geo (derivative right q)

structure LinearOrderTerm (f : Family ℝ) : Prop where
  diff : ∀ p : Point, DifferentiableAt ℝ (f p.toInput) p.x
  value : Geo (atPoint f)
  change : Quadratic (derivative right f)

structure Term (t : Grade) (f : Family ℂ) : Prop where
  diff : ∀ p : Point, DifferentiableAt ℝ (f p.toInput) p.x
  value : First t (atPoint f)
  change : Second t (rate f)

theorem local_eq {E : Type} {f g : Family E} (he : ∀ p, atPoint f p = atPoint g p)
    (p : Point) : f p.toInput =ᶠ[𝓝 p.x] g p.toInput :=
  (p.D.open_U.eventually_mem p.mem).mono fun y hy => he ⟨p.toInput,y,hy⟩

namespace Moving

theorem direction (s : Side) : Moving (fun a => a.direction s) where
  diff p := by
    cases s
    · exact p.D.U₁_diff p.d p.mem
    · exact p.D.U₂_diff p.d p.mem
  value := V0.direction s
  change := V1.direction right s

theorem N (s : Side) : Moving (fun a => (a.phase s).N) :=
  ⟨fun p => (p.phase s).normal_diff p.mem.1,V0.N s,V1.normal right s⟩

theorem R : Moving (fun a => a.D.R a.d) :=
  ⟨fun p => p.D.R_diff p.d p.mem,V0.R,V1.R right⟩

end Moving

namespace ConstantOrder

theorem const (r : ℝ) : ConstantOrder (fun _ _ => r) where
  diff _ := differentiableAt_const _
  value := Coeff.const r
  change := Geo.zero.congr fun p => by simp [derivative]

theorem d : ConstantOrder (fun a _ => a.d) where
  diff _ := differentiableAt_const _
  value := Coeff.var .d
  change := Geo.zero.congr fun p => by simp [derivative]

theorem s : ConstantOrder (fun a => a.D.s) :=
  ⟨fun p => p.D.s_diff p.mem,.var .s,Geo.deriv_s right⟩

theorem S : ConstantOrder (fun a => a.D.S a.d) :=
  ⟨fun p => p.D.S_diff p.d p.mem,.var .S,Geo.deriv_S right⟩

theorem H : ConstantOrder (fun a => a.D.H a.d) :=
  ⟨fun p => p.D.H_diff p.d p.mem,.var .H,Geo.deriv_H right⟩

theorem invH : ConstantOrder (fun a x => (a.D.H a.d x)⁻¹) :=
  ⟨fun p => p.D.H_inv_diff p.pos p.mem,.var .invH,Geo.deriv_invH right⟩

variable {f g : Family ℝ}

theorem add (h : ConstantOrder f) (k : ConstantOrder g) :
    ConstantOrder (fun a x => f a x + g a x) where
  diff p := (h.diff p).add (k.diff p)
  value := h.value.add k.value
  change := (h.change.add k.change).congr fun p => by
    simp only [derivative,fderiv_fun_add (h.diff p) (k.diff p),add_apply]

theorem mul (h : ConstantOrder f) (k : ConstantOrder g) :
    ConstantOrder (fun a x => f a x * g a x) where
  diff p := (h.diff p).mul (k.diff p)
  value := h.value.mul k.value
  change := ((k.change.left h.value).add (h.change.left k.value)).congr fun p => by
    simp only [atPoint,derivative,fderiv_fun_mul (h.diff p) (k.diff p),add_apply,smul_apply,smul_eq_mul]

end ConstantOrder

namespace LinearOrderTerm
variable {f g : Family ℝ}

theorem congr (h : LinearOrderTerm f) (he : ∀ p, atPoint f p = atPoint g p) :
    LinearOrderTerm g where
  diff p := (h.diff p).congr_of_eventuallyEq (local_eq he p).symm
  value := h.value.congr he
  change := h.change.congr fun p => by rw [derivative,derivative,(local_eq he p).fderiv_eq (𝕜 := ℝ)]

theorem add (h : LinearOrderTerm f) (k : LinearOrderTerm g) :
    LinearOrderTerm (fun a x => f a x + g a x) where
  diff p := (h.diff p).add (k.diff p)
  value := h.value.add k.value
  change := (h.change.add k.change).congr fun p => by
    simp only [derivative,fderiv_fun_add (h.diff p) (k.diff p),add_apply]

theorem sub (h : LinearOrderTerm f) (k : LinearOrderTerm g) :
    LinearOrderTerm (fun a x => f a x - g a x) where
  diff p := (h.diff p).sub (k.diff p)
  value := h.value.sub k.value
  change := (h.change.sub k.change).congr fun p => by
    simp only [derivative,fderiv_fun_sub (h.diff p) (k.diff p),sub_apply]

theorem scale (h : LinearOrderTerm f) (k : ConstantOrder g) :
    LinearOrderTerm (fun a x => g a x * f a x) where
  diff p := (k.diff p).mul (h.diff p)
  value := h.value.left k.value
  change := ((h.change.left k.value).add (h.value.product k.change)).congr fun p => by
    simp only [atPoint,derivative,fderiv_fun_mul (k.diff p) (h.diff p),add_apply,smul_apply,smul_eq_mul]

theorem complex (h : LinearOrderTerm f) : Term 0 (fun a x => (f a x : ℂ)) where
  diff p := Complex.ofRealCLM.differentiableAt.comp p.x (h.diff p)
  value := h.value.first
  change := h.change.second.congr fun p =>
    (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp p.x
      (h.diff p).hasFDerivAt).fderiv (p.D.U₂ p.d p.x)).symm

end LinearOrderTerm

end Curvature.Initial.Rows
