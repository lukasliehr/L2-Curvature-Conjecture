import Curvature.Parabolic.Interior.Mixed.Array

/-!
# Differentiating a scalar coefficient along the spatial graph

Lemma 72.20, `st:fd096-2:spatial-remainders`. Only the y, height and
slope components vary. Work on the original open domain throughout.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.SpatialRemainders
open Parabolic.Interior (Event D D_smooth)
open Parabolic.Interior.Mixed (jet smooth post first_eq second_eq)
open Parabolic.Graph (Plane)
open Sobolev (axis directional)

abbrev Source := Event × ℝ × Plane
abbrev Coef := Source → ℝ
def Y (i : Fin 2) : Source := ((0,axis i),0,0)
def B : Source := (0,1,0)
def P (i : Fin 2) : Source := (0,0,axis i)
def der (a : Source) (f : Coef) (z : Source) := fderiv ℝ f z a

structure Graph where
  r : Event → ℝ
  Ω : Set Event
  O : Set Source
  opened : IsOpen Ω
  target : IsOpen O
  smooth : ContDiffOn ℝ ∞ r Ω
  into : ∀ x ∈ Ω, (x,r x,D r x) ∈ O

namespace Graph
variable (p : Graph)

def graph (x : Event) : Source := (x,p.r x,D p.r x)
def eval (f : Coef) := f ∘ p.graph
def first (i : Fin 2) := jet [some i] p.r
def second (i j : Fin 2) := jet [some i,some j] p.r

theorem graph_smooth : ContDiffOn ℝ ∞ p.graph p.Ω :=
  contDiffOn_id.prodMk (p.smooth.prodMk (D_smooth p.opened p.smooth))

theorem eval_smooth {f : Coef} (hf : ContDiffOn ℝ ∞ f p.O) :
    ContDiffOn ℝ ∞ (p.eval f) p.Ω :=
  hf.comp p.graph_smooth (fun _ hx => p.into _ hx)

theorem der_smooth {f : Coef} (hf : ContDiffOn ℝ ∞ f p.O) (a : Source) :
    ContDiffOn ℝ ∞ (der a f) p.O :=
  (hf.fderiv_of_isOpen p.target (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem first_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (p.first i) p.Ω :=
  Parabolic.Interior.Mixed.smooth p.opened p.smooth _

theorem second_smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (p.second i j) p.Ω :=
  Parabolic.Interior.Mixed.smooth p.opened p.smooth _

theorem graph_derivative {x : Event} (hx : x ∈ p.Ω) (i : Fin 2) :
    fderiv ℝ p.graph x (0,axis i) = Y i + p.first i x • B +
      ∑ a, p.second i a x • P a := by
  have hh := (p.smooth.contDiffAt (p.opened.mem_nhds hx)).differentiableAt (by simp)
  have hk := ((D_smooth p.opened p.smooth).contDiffAt (p.opened.mem_nhds hx)).differentiableAt
    (by simp)
  have he := (hasFDerivAt_id x).prodMk (hh.hasFDerivAt.prodMk hk.hasFDerivAt)
  have hs : fderiv ℝ (D p.r) x (0,axis i) = ∑ a, p.second i a x • axis a := by
    rw [← Parabolic.Interior.D_eq hk,← Sobolev.sum_coord_axis (D (D p.r) x i)]
    exact Finset.sum_congr rfl fun a _ => congrArg (· • axis a) (second_eq p.opened p.smooth hx i a)
  refine (DFunLike.congr_fun he.fderiv (0,axis i)).trans ?_
  change ((0,axis i),p.first i x,fderiv ℝ (D p.r) x (0,axis i)) = _
  rw [hs,Fin.sum_univ_two,Fin.sum_univ_two]
  simp [Y,B,P,Prod.mk_add_mk,Prod.smul_mk]

theorem chain {f : Coef} (hf : ContDiffOn ℝ ∞ f p.O) (i : Fin 2) :
    EqOn (jet [some i] (p.eval f)) (fun y =>
      p.eval (der (Y i) f) y + p.eval (der B f) y * p.first i y +
      ∑ a, p.eval (der (P a) f) y * p.second i a y) p.Ω := by
  intro x hx
  change fderiv ℝ (f ∘ p.graph) x (0,axis i) = _
  have hfg : DifferentiableAt ℝ f (p.graph x) :=
    (hf.contDiffAt (p.target.mem_nhds (p.into x hx))).differentiableAt (by simp)
  rw [fderiv_comp x hfg
    ((p.graph_smooth.contDiffAt (p.opened.mem_nhds hx)).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,p.graph_derivative hx]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,eval,der,Function.comp_apply,mul_comm]

end Graph
end Curvature.Initial.SpatialRemainders
