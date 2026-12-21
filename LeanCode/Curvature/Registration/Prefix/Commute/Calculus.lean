import Curvature.Registration.Prefix.Commute.Words
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentiating expressions in a parallel frame

For `jet:commute` keep all the actual jet components as scalar functions.
The rules below act on one full word at a time and distribute new
derivatives to the fronts of the existing subwords.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Registration.Prefix.Commute

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} {f g : E → ℝ} {a b : ℝ}

/-- The full differential exists, and has this value on the specified vector. -/
structure Slope (x v : E) (f : E → ℝ) (a : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  val : fderiv ℝ f x v = a

namespace Slope

theorem const (x v : E) (r : ℝ) : Slope x v (fun _ => r) 0 :=
  ⟨differentiableAt_const _,by simp⟩

theorem congr (h : Slope x v f a) (k : Slope x v g b)
    {s : Set E} (hx : x ∈ s) (hu : UniqueDiffWithinAt ℝ s x)
    (he : f =ᶠ[𝓝[s] x] g) : a = b := by
  rw [← h.val,← k.val,← fderivWithin_eq_fderiv hu h.diff,← fderivWithin_eq_fderiv hu k.diff,
    he.fderivWithin_eq (he.eq_of_nhdsWithin hx)]

theorem add (h : Slope x v f a) (k : Slope x v g b) :
    Slope x v (fun y => f y + g y) (a+b) := by
  refine ⟨h.diff.add k.diff,?_⟩
  rw [fderiv_fun_add h.diff k.diff,add_apply,h.val,k.val]

theorem sub (h : Slope x v f a) (k : Slope x v g b) :
    Slope x v (fun y => f y - g y) (a-b) := by
  refine ⟨h.diff.sub k.diff,?_⟩
  rw [fderiv_fun_sub h.diff k.diff,sub_apply,h.val,k.val]

theorem neg (h : Slope x v f a) : Slope x v (fun y => -f y) (-a) := by
  simpa only [zero_sub] using (const x v 0).sub h

theorem mul (h : Slope x v f a) (k : Slope x v g b) :
    Slope x v (fun y => f y * g y) (a*g x + f x*b) := by
  refine ⟨h.diff.mul k.diff,?_⟩
  rw [fderiv_fun_mul h.diff k.diff,add_apply,smul_apply,smul_apply,h.val,k.val,
    smul_eq_mul,smul_eq_mul]
  ring

theorem left (r : ℝ) (h : Slope x v f a) :
    Slope x v (fun y => r * f y) (r*a) := by
  simpa only [zero_mul,zero_add] using (const x v r).mul h

theorem sum {ι : Type*} [Fintype ι] {F : ι → E → ℝ} {A : ι → ℝ}
    (h : ∀ i, Slope x v (F i) (A i)) :
    Slope x v (fun y => ∑ i, F i y) (∑ i, A i) := by
  refine ⟨DifferentiableAt.fun_sum (fun i _ => (h i).diff),?_⟩
  rw [fderiv_fun_sum (fun i _ => (h i).diff),sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).val

end Slope

def JetSlope (x v : E) (X : E → Jet) (U : Jet) :=
  ∀ l, 4 ≤ l.length → Slope x v (fun y => X y l) (U l)

variable {X Y : E → Jet} {U V : Jet}

theorem JetSlope.prepend (h : JetSlope x v X U) (l : Word) :
    JetSlope x v (fun y => pre l (X y)) (pre l U) := by
  intro J hJ
  exact h _ (by rw [List.length_append]; omega)

/-- Linear and bilinear expressions are tested only on jet paths with
the specified derivative. No choice of off-domain representative occurs. -/
def LinearRule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Jet → ℝ) :=
  ∀ {x v : E} {X : E → Jet} {U}, JetSlope x v X U →
    Slope x v (fun y => F (X y)) (F U)

def ProductRule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Jet → Jet → ℝ) :=
  ∀ {x v : E} {X Y : E → Jet} {U V}, JetSlope x v X U → JetSlope x v Y V →
    Slope x v (fun y => F (X y) (Y y)) (F U (Y x) + F (X x) V)

theorem ProductRule.coordinate (r : ℝ) {l m : Word} (hl : 4 ≤ l.length) (hm : 4 ≤ m.length) :
    ProductRule E (fun X Y => r * X l * Y m) := by
  intro x v X Y U V h k
  convert (Slope.left r (h l hl)).mul (k m hm) using 1

variable {B C : Jet → Jet → ℝ}

theorem ProductRule.add (h : ProductRule E B) (k : ProductRule E C) :
    ProductRule E (fun X Y => B X Y + C X Y) := by
  intro x v X Y U V hx hy
  convert (h hx hy).add (k hx hy) using 1
  ring

theorem ProductRule.sub (h : ProductRule E B) (k : ProductRule E C) :
    ProductRule E (fun X Y => B X Y - C X Y) := by
  intro x v X Y U V hx hy
  convert (h hx hy).sub (k hx hy) using 1
  ring

theorem ProductRule.neg (h : ProductRule E B) : ProductRule E (fun X Y => -B X Y) := by
  intro x v X Y U V hx hy
  convert (h hx hy).neg using 1
  ring

theorem ProductRule.left (r : ℝ) (h : ProductRule E B) :
    ProductRule E (fun X Y => r * B X Y) := by
  intro x v X Y U V hx hy
  convert Slope.left r (h hx hy) using 1
  exact (mul_add _ _ _).symm

theorem ProductRule.swap (h : ProductRule E B) : ProductRule E (fun X Y => B Y X) := by
  intro x v X Y U V hx hy
  rw [add_comm]
  exact h hy hx

theorem ProductRule.sum {ι : Type*} [Fintype ι] {F : ι → Jet → Jet → ℝ}
    (h : ∀ i, ProductRule E (F i)) : ProductRule E (fun X Y => ∑ i, F i X Y) := by
  intro x v X Y U V hx hy
  rw [← Finset.sum_add_distrib]
  exact Slope.sum (F := fun i y => F i (X y) (Y y)) fun i => h i hx hy

theorem ProductRule.distribute (h : ProductRule E B) (A : Word)
    (hx : JetSlope x v X U) :
    Slope x v (fun y => Commute.distribute A fun l r => B (pre l (X y)) (pre r (X y)))
      (Commute.distribute A fun l r =>
        B (pre l U) (pre r (X x)) + B (pre l (X x)) (pre r U)) := by
  unfold Commute.distribute
  exact Slope.sum (F := fun S y => B (pre (pick A S) (X y))
    (pre (pick A (opposite S)) (X y))) fun _ => h (hx.prepend _) (hx.prepend _)

end Curvature.Registration.Prefix.Commute
