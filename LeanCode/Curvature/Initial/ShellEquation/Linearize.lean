import Curvature.Initial.ShellEquation.Argument

/-!
# Both derivatives of the shell right-hand side

In the second pass the first-source term, the lower-order
coefficients and the principal term each contribute. In particular
the two explicit rotation and graph derivative products retain
their multiplicity when the two rotation slots coincide.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellEquation
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip)
open Parabolic.Interior (Event D dt)
open Parabolic.Interior.Mixed (MatrixField principal drift)
open Local.Rotation (Index)
open Local (rotate)
open RotationCharts (Q)
open Strip (Uniform)
open Sobolev (axis directional)
open ShellAngular (family r v)
open OverlapCoefficients (Domain chartA chartF)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {η d CL CG : ℝ} {g k : Field} {i : Index} {l : Plane} {x : Event}

open ShellComposition (dir J argument A F P variationA variationP)
variable {j m : Fin 2} {u : Family} {h : Event → ℝ}

private theorem collect_rhs
    (a : ShellComposition.Index → Fin 2 → Fin 2 → ℝ)
    (b : ShellComposition.Index → ℝ)
    (H W : Fin 2 → Fin 2 → ℝ) (V : Option (Fin 2) → ℝ) (j : Fin 2) :
    (∑ p, ∑ q, ((a (.inr j) p q + ∑ o, a (.inl o) p q * V o) * H p q + W p q)) +
        (b (.inr j) + ∑ o, b (.inl o) * V o) =
      ((∑ p, ∑ q, a (.inr j) p q * H p q) + b (.inr j)) +
        (∑ o, ((∑ p, ∑ q, a (.inl o) p q * H p q) + b (.inl o)) * V o) +
        ∑ p, ∑ q, W p q := by
  simp only [Fintype.sum_option,Fin.sum_univ_two]
  ring

namespace Variation

variable (hU : Variation u h l j) (hx : x ∈ Ω)
    (ha : ContDiffOn ℝ ∞ (chartA g i) (univ ×ˢ Λ))
    (hf : ContDiffOn ℝ ∞ (chartF g k i) (univ ×ˢ Λ))
include hU hx ha hf

theorem rhs (s : Slots) :
    Partial l j (fun y => P g k i y (u y) s x) (variationP g k i l (u l) s j h x) := by
  have he := (Partial.sum fun a => Partial.sum fun b =>
    (hU.matrix hx ha s a b).mul (hU.hessian hx a b)).add (hU.lower hx hf s)
  refine he.replace ?_
  exact collect_rhs (fun t a b => A g i l (u l) (t::s) a b x)
    (fun t => F g k i l (u l) (t::s) x) (fun a b => D (D (u l)) x a b)
    (fun a b => A g i l (u l) s a b x * D (D h) x a b) (fun o => J o h x) j

theorem rhs_second {v : Family} {w : Event → ℝ} (hV : Variation v w l j) (t : Fin 2) :
    Partial l j (fun y => variationP g k i y (u y) [] t (v y) x)
      (variationP g k i l (u l) [] t w x - P g k i l (u l) [.inr t] x +
        ShellComposition.second g k i l (u l) t j (v l) h x) := by
  have he := ((hU.rhs hx ha hf [.inr t]).add (Partial.sum fun o =>
    (hU.rhs hx ha hf [.inl o]).mul (hV.component hx o))).add
      (Partial.sum fun a => Partial.sum fun b =>
        (hU.matrix hx ha [] a b).mul (hV.hessian hx a b))
  refine he.replace ?_
  simp only [ShellComposition.second,variationP,Finset.sum_add_distrib]
  ring

end Variation

theorem reorder (g k : Field) (i : Index) (l : Plane) (u v : Event → ℝ) (x : Event) (j : Fin 2) :
    variationP g k i l u [] j v x =
      principal (ShellComposition.principal g i l u) v x +
        drift (ShellComposition.drift g k i l u) v x +
        ShellComposition.zeroth g k i l u x * v x + ShellComposition.first g k i l u j x := by
  rw [variationP,Fintype.sum_option]
  change ShellComposition.first g k i l u j x +
      (ShellComposition.zeroth g k i l u x * v x + drift (ShellComposition.drift g k i l u) v x) +
      principal (ShellComposition.principal g i l u) v x = _
  ring

end Curvature.Initial.ShellEquation
