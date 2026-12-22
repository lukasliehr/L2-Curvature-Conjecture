import Curvature.Initial.Rows.Contractions

/-!
# Same-side support of the differentiated first fields

Lemma `st:fd084-1:scalar-rows`. To express the covariant derivative
of a projected differential remove the variation of the argument.
No opposite-side field can then occur. Use a smaller generating
family here so that this assertion holds term by term.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

abbrev LocalPiece := High ⊕ (Low × Low)

def localPiece (s : Side) : LocalPiece → Piece
  | .inl a => .second s a
  | .inr (a,b) => .same s a b

abbrev LocalSum (s : Side) :=
  Span (fun z => (localPiece s z).count) (fun z => (localPiece s z).eval)

variable {s : Side} {t u : Grade} {f g : Value} {v w : Vector}

theorem local_second (s : Side) (a : High) : LocalSum s (grade s a.kind) (a.eval s) :=
  Span.atom (Sum.inl a : LocalPiece)

theorem local_product (hf : Raw s t f) (hg : Raw s u g) :
    LocalSum s (t+u) (fun p => f p * g p) :=
  hf.product hg fun a b => Span.atom (Sum.inr (a,b) : LocalPiece)

theorem local_hessian (s : Side) (k : Kind) (hv : V0 v) (hw : V0 w) :
    LocalSum s (grade s k) (fun p =>
      p.M.complexHessian (p.scalar s k) p.x (v p) ((p.phase s).project p.x (w p))) := by
  have he (p : Point) := (p.phase s).hessian_coordinates (p.scalar s k) p.x (v p) (w p)
  simp only [he]
  exact Span.sum fun i => Span.sum fun j =>
    (local_second s (.hessian k i j)).left ((hv i).poly.mul (hw j).poly)

theorem local_tan (k : Kind) (hv : Own s v) :
    LocalSum s (grade s k) (fun p => (p.phase s).tan (p.scalar s k) p.x (v p)) := by
  have he (p : Point) := (p.phase s).tan_coordinates (p.scalar s k) p.x (v p)
  rw [← zero_add (grade s k)]
  simp only [he]
  exact Span.sum fun i => local_product (hv i) (own_tan s k i)

theorem local_form (s : Side) (b : Bool) (hv : V0 v) (i j : I) :
    LocalSum s 0 (fun p =>
      (Chart.formD p.M.dot (p.form s b) p.x (v p) (axis i) (axis j) : ℂ)) := by
  have he (p : Point) := p.M.formD_axes (p.form s b) p.x (v p) (axis i) (axis j)
  simp only [he,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Span.sum fun k => Span.sum fun l => Span.sum fun m =>
    (local_second s (.form b k l m)).left
      (((hv k).poly.mul (V0.axis i l).poly).mul (V0.axis j m).poly)

def projectedChange (s : Side) (k : Kind) (v w : Vector) : Value :=
  fun p => fderiv ℝ (fun y => (p.phase s).tan (p.scalar s k) y (w p)) p.x (v p) -
    (p.phase s).tan (p.scalar s k) p.x (p.M.Γ p.x (v p) (w p))

theorem local_projected (s : Side) (k : Kind) (hv : V0 v) (hw : V0 w) :
    LocalSum s (grade s k) (projectedChange s k v w) := by
  have hn := Own.normal s hv
  have ha := local_product (hn.dot hw) (raw s (.normal k))
  rw [zero_add] at ha
  have hb := (local_tan k hn).left ((V0.N s).dot hw).poly
  refine (((local_hessian s k hv hw).sub ha).sub hb).congr fun p => ?_
  have hd : DifferentiableAt ℝ (fun _ : Ambient => w p) p.x := differentiableAt_const _
  rw [projectedChange,(p.phase s).deriv_tan p.mem.1 (scalar_regular s k p) hd]
  simp only [Double.Metric.nabla_apply,fderiv_const_apply,zero_apply,zero_add,Low.eval,Double.Phase.normal]
  abel

theorem alpha_change (p : Point) (s : Side) (v w : Vector) :
    projectedChange s geo v w p =
      -(p.M.dot p.x (p.M.nabla (p.phase s).alpha p.x (v p)) (w p) : ℂ) := by
  let q := p.phase s
  have hh : (fun y => q.tan (p.scalar s geo) y (w p)) =ᶠ[𝓝 p.x]
      fun y => -(p.M.dot y (q.alpha y) (w p) : ℂ) :=
    (p.M.open_set.eventually_mem p.mem.1).mono fun _ hy => q.tan_logA hy _
  have ha := (q.alpha_regular.contDiffAt (p.M.open_set.mem_nhds p.mem.1)).differentiableAt
    one_ne_zero
  have hd : DifferentiableAt ℝ (fun _ : Ambient => w p) p.x := differentiableAt_const _
  have hc := ((p.M.dot_diff p.mem.1).clm_apply ha).clm_apply hd
  have hl := Complex.ofRealCLM.hasFDerivAt.comp p.x hc.hasFDerivAt
  have he := DFunLike.congr_fun hl.neg.fderiv (v p)
  change fderiv ℝ (fun y => -(p.M.dot y (q.alpha y) (w p) : ℂ)) p.x (v p) =
    -(fderiv ℝ (fun y => p.M.dot y (q.alpha y) (w p)) p.x (v p) : ℂ) at he
  rw [projectedChange,hh.fderiv_eq (𝕜 := ℝ),he,p.M.vector_compatible p.mem.1 ha hd]
  simp only [q,Input.scalar,(p.phase s).tan_logA p.mem.1,Double.Metric.nabla_apply,
    fderiv_const_apply,zero_apply,zero_add,Complex.ofReal_add]
  abel

theorem local_alpha (s : Side) (hv : V0 v) (i : I) :
    LocalSum s 0 (fun p => (p.M.nabla (p.phase s).alpha p.x (v p) i : ℂ)) := by
  have he (p : Point) := p.M.inverse_entries p.mem.1 (p.M.nabla (p.phase s).alpha p.x (v p)) i
  simp only [he,Complex.ofReal_sum,Complex.ofReal_mul]
  refine Span.sum fun j => Span.left ?_ (.gen (.inverse i j))
  exact (local_projected s geo hv (.axis j)).neg.congr fun p => by
    rw [alpha_change,neg_neg]

end Curvature.Initial.Rows
