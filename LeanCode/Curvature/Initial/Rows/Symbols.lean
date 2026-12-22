import Curvature.Initial.Rows.Rates

/-!
# Directional derivatives with symbol counts

For `st:fd084-1:symbol-rows` the first derivative of a symbol or
logarithmic lapse has only one possible normal component. It comes
with dH. When differentiated again, the second direction is tangent
to that component's own side.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

theorem scalar_regular (s : Side) (k : Kind) (p : Point) :
    ContDiffAt ℝ 2 (p.scalar s k) p.x := by
  cases k
  · exact (p.phase s).logA_complex p.mem.1
  · exact (p.regular s).contDiffAt (p.M.open_set.mem_nhds p.mem.1)

def along (s : Side) (f : Family ℂ) : Family ℂ :=
  fun a x => fderiv ℝ (f a) x (a.direction s x)

theorem scalar_first (u s : Side) (k : Kind) :
    First (grade s k) (atPoint (along u fun a => a.scalar s k)) := by
  have ht := tan_value s k (V0.direction u)
  have hn := (normal s k).left (Polynomial.gen .H)
  have he (p : Point) := (p.phase s).differential_split (p.scalar s k) p.x (p.direction u p.x)
  by_cases h : s = u
  · subst u
    refine ht.congr fun p => ?_
    have hz : p.M.dot p.x ((p.phase s).N p.x) (p.direction s p.x) = 0 := by
      rw [p.M.symmetric p.mem.1]
      cases s
      · exact p.D.U₁_first p.d p.mem
      · exact p.D.U₂_second p.d p.mem
    simp only [atPoint,along,he,hz,Complex.ofReal_zero,zero_mul,add_zero]
  · refine (ht.add hn).congr fun p => ?_
    have hz : p.M.dot p.x ((p.phase s).N p.x) (p.direction u p.x) = p.d * p.D.H p.d p.x := by
      rw [p.M.symmetric p.mem.1]
      cases s <;> cases u
      · exact (h rfl).elim
      · exact p.D.U₂_first p.pos p.mem
      · exact p.D.U₁_second p.pos p.mem
      · exact (h rfl).elim
    simp only [atPoint,along,he,hz,Complex.ofReal_mul,Variable.eval,Double.Phase.normal]
    ring

namespace Term

variable {f g : Family ℂ} {t : Grade}

theorem congr (h : Term t f) (he : ∀ p, atPoint f p = atPoint g p) :
    Term t g where
  diff p := (h.diff p).congr_of_eventuallyEq (local_eq he p).symm
  value := h.value.congr he
  change := h.change.congr fun p => by rw [rate,rate,(local_eq he p).fderiv_eq (𝕜 := ℝ)]

theorem add (h : Term t f) (k : Term t g) : Term t (fun a x => f a x + g a x) where
  diff p := (h.diff p).add (k.diff p)
  value := h.value.add k.value
  change := (h.change.add k.change).congr fun p => by
    simp only [rate,fderiv_fun_add (h.diff p) (k.diff p),add_apply]

theorem scale (h : Term t f) {q : Family ℝ} (k : ConstantOrder q) :
    Term t (fun a x => (q a x : ℂ) * f a x) where
  diff p := (Complex.ofRealCLM.differentiableAt.comp p.x (k.diff p)).mul (h.diff p)
  value := h.value.left k.value.poly
  change := by
    have hh := two h.value k.change.first
    rw [add_zero] at hh
    refine ((h.change.left k.value.poly).add hh).congr fun p => ?_
    have hl := Complex.ofRealCLM.hasFDerivAt.comp p.x (k.diff p).hasFDerivAt
    change _ = fderiv ℝ (fun x => (Complex.ofRealCLM ∘ q p.toInput) x * f p.toInput x)
      p.x (p.D.U₂ p.d p.x)
    rw [fderiv_fun_mul hl.differentiableAt (h.diff p),hl.fderiv,add_apply,smul_apply,smul_apply]
    rfl

theorem times (h : Term t f) (s : Side) :
    Term (t + unitGrade s) (fun a x => f a x * a.symbol s x) where
  diff p := (h.diff p).mul ((scalar_regular s sym p).differentiableAt (by norm_num))
  value := h.value.sym_right s
  change := by
    refine ((two h.value (scalar_first right s sym)).add
      (h.change.sym_right s)).congr fun p => ?_
    have hh : DifferentiableAt ℝ (p.symbol s) p.x :=
      (scalar_regular s sym p).differentiableAt (by norm_num)
    simp only [rate,atPoint,along,Input.scalar,symbol,Input.direction,fderiv_fun_mul
      (h.diff p) hh,add_apply,smul_apply,smul_eq_mul]
    ring

theorem projected (s : Side) (k : Kind) {v : Family Ambient} (hv : Moving v) :
    Term (grade s k) (fun a x => (a.phase s).tan (a.scalar s k) x (v a x)) where
  diff p := (p.phase s).diff_tan_apply p.mem.1 (scalar_regular s k p) (hv.diff p)
  value := tan_value s k hv.value
  change := by
    have hn := Own.normal s (V0.direction right)
    have h₁ := same (hn.dot hv.value) (raw s (.normal k))
    rw [zero_add] at h₁
    have h₂ := (tan_own k hn).left ((V0.N s).dot hv.value).poly
    refine ((((hessian s k (V0.direction right) hv.value).add (tan_first s k hv.change)).sub
      h₁).sub h₂).congr fun p => ?_
    exact ((p.phase s).deriv_tan p.mem.1 (scalar_regular s k p) (hv.diff p) _).symm

theorem normal_right (k : Kind) :
    Term (grade right k) (fun a x => (a.d : ℂ) * a.D.second.normal (a.scalar right k) x) where
  diff p := (p.D.second.diff_normal p.mem.1 (scalar_regular right k p)).const_mul _
  value := normal right k
  change := by
    have hn := Own.normal right (V0.direction right)
    refine (((hessian right k (.N right) (.direction right)).add
      (tan_own k hn)).left (.gen .d)).congr fun p => ?_
    have h := p.D.second.diff_normal p.mem.1 (scalar_regular right k p)
    simp only [rate,Variable.eval,Input.phase,Input.direction,(h.hasFDerivAt.const_mul
      (p.d : ℂ)).fderiv,smul_apply,smul_eq_mul]
    exact congrArg ((p.d : ℂ) * ·) (p.D.second.deriv_normal p.mem.1
      (scalar_regular right k p) (p.D.U₂_second p.d p.mem)).symm

theorem scalar (s : Side) (k : Kind) : Term (grade s k) (along left fun a => a.scalar s k) := by
  have ht := projected s k (Moving.direction left)
  cases s
  · refine ht.congr fun p => ?_
    exact p.D.first.tan_of_tangent p.mem.1 _ (p.D.U₁_first p.d p.mem)
  · refine (ht.add ((normal_right k).scale ConstantOrder.H)).congr fun p => ?_
    simp only [atPoint,along,Input.phase,Input.direction]
    rw [p.D.second.differential_split,p.M.symmetric p.mem.1,p.D.U₁_second p.pos p.mem,
      Complex.ofReal_mul]
    ring

end Term

end Curvature.Initial.Rows
