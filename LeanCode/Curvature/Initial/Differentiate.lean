import Curvature.Initial.Differentiate.Line
import Curvature.Optical.Background.Partials
import Curvature.Fourier.Background.Calculus
import Curvature.Sobolev.WeakDerivative

/-!
# Smooth phase integrals on bounded frequency sets

Lemma 63.17 (`st:fd085-1:differentiate`). Induction on the order
uses the same frequency cutoff and two new smooth amplitudes at each step.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real Manifold ContDiff Topology
noncomputable section

namespace Curvature.Initial.Differentiate
open Angular (Sphere Space)
open Sobolev (axis)

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

variable {p : Space × Sphere → ℝ} {b : Space × Sphere → ℂ}
    {h : Space → ℂ} {R : ℝ}

section First
variable (hp : ContMDiff M 𝓘(ℝ,ℝ) ∞ p) (hb : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)
    (hh : MemLp h 2 volume) (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0)

include hp hb hh hs

theorem first :
    ContDiffOn ℝ 1 (T p b h) univ ∧
      ∀ x ∈ (univ : Set Space), ∀ v : Space,
        fderiv ℝ (T p b h) x v = ∑ j, v j • rate p b h j x :=
  Optical.coordinate_partials (A := rate p b h) isOpen_univ
    (fun j => (derivatives hp hb hh hs j).2.continuousOn)
    (fun j x _ => (derivatives hp hb hh hs j).1 x)

theorem derivative (j : Fin 3) (x : Space) :
    fderiv ℝ (T p b h) x (axis j) =
      Complex.I * T p (leading p b j) (radial h) x + T p (partialX j b) h x := by
  rw [(first hp hb hh hs).2 x trivial]
  simp [axis,ite_smul,rate,Finset.sum_add_distrib]

theorem weak (j : Fin 3) (U : TopologicalSpace.Opens Space) :
    Sobolev.HasWeakDeriv volume U [axis j] (T p b h) (rate p b h j) := by
  have he : rate p b h j = fun x => fderiv ℝ (T p b h) x (axis j) :=
    funext fun x => (derivative hp hb hh hs j x).symm
  rw [he]
  exact Sobolev.hasWeakDeriv_of_contDiffOn ((first hp hb hh hs).1.mono (subset_univ _)) _

end First

theorem smooth (hp : ContMDiff M 𝓘(ℝ,ℝ) ∞ p) (hb : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)
    (_hR : 0 < R) (hh : MemLp h 2 volume) (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0) :
    ContDiff ℝ ∞ (T p b h) := by
  refine contDiffOn_univ.mp (contDiffOn_infty.mpr ?_)
  intro n
  induction n generalizing b h with
  | zero => exact (first hp hb hh hs).1.of_le (by simp)
  | succ n ih =>
    obtain ⟨hc,he⟩ := first hp hb hh hs
    refine Fourier.higher_regularity isOpen_univ (hc.differentiableOn one_ne_zero) fun v => ?_
    have hr (j : Fin 3) : ContDiffOn ℝ n (rate p b h j) univ :=
      (contDiffOn_const.mul
        (ih (leading_smooth hp hb j) (radial_mem hh hs) (radial_support hs))).add
        (ih (partial_smooth hb j) hh hs)
    exact (Fourier.finite_combinations Finset.univ v (H := rate p b h)
      (fun j _ => hr j)).congr fun x hx => he x hx v

end Curvature.Initial.Differentiate
