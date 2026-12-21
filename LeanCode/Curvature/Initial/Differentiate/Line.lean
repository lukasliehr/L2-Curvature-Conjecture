import Curvature.Initial.Differentiate.Kernel
import Curvature.Initial.Differentiate.Measure

/-!
# Continuous coordinate partials of phase integrals

Lemma 63.17 (`st:fd085-1:differentiate`). Dominate the two terms
of each coordinate derivative on a neighborhood before integrating.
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

def rate (p : Space × Sphere → ℝ) (b : Space × Sphere → ℂ) (h : Space → ℂ)
    (j : Fin 3) (x : Space) :=
  Complex.I * T p (leading p b j) (radial h) x + T p (partialX j b) h x

variable (hp : ContMDiff M 𝓘(ℝ,ℝ) ∞ p) (hb : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)
    (hh : MemLp h 2 volume) (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0)

include hp hb hh hs

theorem rate_eq (j : Fin 3) (x : Space) :
    rate p b h j x = normalization •
      ∫ ξ, Fourier.partialValue (integrand p b h) (axis j) x ξ := by
  have ha := integrable hp.continuous.measurable (leading_smooth hp hb j).continuous
    (radial_mem hh hs) (radial_support hs) x
  have hd := integrable hp.continuous.measurable (partial_smooth hb j).continuous hh hs x
  simp only [pointwise hp hb,rate,T]
  rw [integral_add (ha.const_mul _) hd,integral_const_mul,smul_add,mul_smul_comm]

private theorem derivatives_on (j : Fin 3) (x : Space) :
    (∀ z ∈ ball x 1, HasDerivAt (fun t : ℝ => T p b h (z + t • axis j)) (rate p b h j z) 0) ∧
      ContinuousOn (rate p b h j) (ball x 1) := by
  obtain ⟨g,hg,h₁⟩ := majorant p (leading_smooth hp hb j).continuous
    (radial_mem hh hs) (radial_support hs) x
  obtain ⟨k,hk,h₂⟩ := majorant p (partial_smooth hb j).continuous hh hs x
  have hm : ∀ᵐ ξ ∂volume, ∀ z ∈ ball x 1,
      ‖Fourier.partialValue (integrand p b h) (axis j) z ξ‖ ≤ (g+k) ξ := by
    refine .of_forall fun ξ z hz => ?_
    rw [pointwise hp hb]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul]
    exact add_le_add (h₁ ξ z hz) (h₂ ξ z hz)
  have he := Fourier.parameter_integral (G := integrand p b h) isOpen_ball (axis j)
    (fun ξ => ((integrand_smooth hp hb h ξ).of_le (by simp)).contDiffOn)
    (fun z _ => integrable hp.continuous.measurable hb.continuous hh hs z) (hg.add hk) hm
  constructor
  · intro z hz
    rw [rate_eq hp hb hh hs]
    exact (he.2.1 z hz).const_smul normalization
  · exact (he.2.2.const_smul normalization).congr fun z _ => rate_eq hp hb hh hs j z

theorem derivatives (j : Fin 3) :
    (∀ x, HasDerivAt (fun t : ℝ => T p b h (x + t • axis j)) (rate p b h j x) 0) ∧
      Continuous (rate p b h j) :=
  ⟨fun x => (derivatives_on hp hb hh hs j x).1 x (mem_ball_self zero_lt_one),
    continuous_iff_continuousAt.mpr fun x =>
      (derivatives_on hp hb hh hs j x).2.continuousAt (ball_mem_nhds x zero_lt_one)⟩

end Curvature.Initial.Differentiate
