import Curvature.Restart.WeightedExterior.Parts

/-!
# Integrated weighted Hessian identity

A finite tuple index keeps the two contractions in the same order
on both sides. No summability condition is needed at infinity.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Transport (smooth_part)
open Sobolev (CompactIn)

def full (g : X → Mat) (m n : X → ℝ) (x : X) :=
  ∑ z : Four, coeff g m z.1 z.2.1 z.2.2.1 z.2.2.2 x * N n z.1 z.2.1 x *
    N n z.2.2.1 z.2.2.2 x

def mainTerm (g : X → Mat) (m n : X → ℝ) (x : X) :=
  (m x * ∑ i, ∑ r, (g x)⁻¹ i r * N n i r x)^2

def remTerm (g : X → Mat) (m n : X → ℝ) (x : X) :=
  ∑ z : Four, correction n (coeff g m z.1 z.2.1 z.2.2.1 z.2.2.2)
    z.1 z.2.1 z.2.2.1 z.2.2.2 x

theorem main_expand (g : X → Mat) (m n : X → ℝ) (x : X) :
    mainTerm g m n x =
      ∑ z : Four, coeff g m z.1 z.2.1 z.2.2.1 z.2.2.2 x *
        N n z.2.1 z.2.2.2 x * N n z.1 z.2.2.1 x := by
  simp only [mainTerm,sq,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  ring

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h

variable (hm : Multiplier R M m)
include hm

theorem coeff_smooth (i j r t : Idx) :
    ContDiffOn ℝ ∞ (coeff g m i j r t) (exterior R) :=
  ((hm.smooth.mul hm.smooth).mul (h.smooth_a i r)).mul (h.smooth_a j t)

omit h in
theorem coeff_compact (g : X → Mat) (i j r t : Idx) :
    CompactIn (exterior R) (coeff g m i j r t) := by
  refine ⟨tsupport m,hm.compact,hm.support,fun y _ hy => ?_⟩
  simp [coeff,image_eq_zero_of_notMem_tsupport hy]

theorem supported_integral {f : X → ℝ} (hf : ContinuousOn f (exterior R)) (i j r t : Idx) :
    Integrable (fun x => coeff g m i j r t x * f x) (vol (exterior R)) := by
  refine integrable_supported ((h.coeff_smooth hm i j r t).continuousOn.mul hf) ?_
  obtain ⟨K,hK,hs,hh⟩ := coeff_compact hm g i j r t
  exact ⟨K,hK,hs,fun x hx hz => mul_eq_zero_of_left (hh x hx hz) _⟩

theorem integrated :
    Integrable (full g m n) (vol (exterior R)) ∧
    Integrable (fun x => mainTerm g m n x + remTerm g m n x) (vol (exterior R)) ∧
    (∫ x, full g m n x ∂vol (exterior R)) =
      ∫ x, mainTerm g m n x + remTerm g m n x ∂vol (exterior R) := by
  let A (z : Four) := coeff g m z.1 z.2.1 z.2.2.1 z.2.2.2
  let F (z : Four) (x : X) := A z x * N n z.1 z.2.1 x * N n z.2.2.1 z.2.2.2 x
  let G (z : Four) (x : X) := A z x * N n z.2.1 z.2.2.2 x * N n z.1 z.2.2.1 x
  let E (z : Four) := correction n (A z) z.1 z.2.1 z.2.2.1 z.2.2.2
  let μ := vol (exterior R)
  have hc (z) : ContDiffOn ℝ ∞ (A z) (exterior R) := h.coeff_smooth hm _ _ _ _
  have hn (i j) : ContinuousOn (N n i j) (exterior R) :=
    (smooth_part (smooth_part h.n_smooth j) i).continuousOn
  have ha (z : Four) (_ : z ∈ Finset.univ) : Integrable (F z) μ := by
    unfold F A
    simp only [mul_assoc]
    exact h.supported_integral hm ((hn _ _).mul (hn _ _)) _ _ _ _
  have hb (z : Four) : Integrable (G z) μ := by
    unfold G A
    simp only [mul_assoc]
    exact h.supported_integral hm ((hn _ _).mul (hn _ _)) _ _ _ _
  have hd (z : Four) : Integrable (E z) μ := by
    refine integrable_supported ((smooth_part h.n_smooth _).continuousOn.mul
      ((((smooth_part (hc z) _).continuousOn).mul (hn _ _)).sub
        (((smooth_part (hc z) _).continuousOn).mul (hn _ _)))) ?_
    refine ⟨tsupport m,hm.compact,hm.support,fun y _ hy => ?_⟩
    have hz : A z =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with u hu
      simp [A,coeff,show m u = 0 from hu]
    simp [E,correction,part,hz.fderiv_eq]
  have hi (z : Four) (_ : z ∈ Finset.univ) : Integrable (fun x => G z x + E z x) μ :=
    (hb z).add (hd z)
  have he : (fun x => mainTerm g m n x + remTerm g m n x) = fun x => ∑ z : Four, (G z x + E z x) :=
    funext fun x => by rw [main_expand,Finset.sum_add_distrib]; rfl
  change Integrable (fun x => ∑ z : Four, F z x) μ ∧ Integrable _ μ ∧
    (∫ x, ∑ z : Four, F z x ∂μ) = ∫ x, mainTerm g m n x + remTerm g m n x ∂μ
  rw [he]
  refine ⟨integrable_finsetSum _ ha,integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ ha,integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_add (hb z) (hd z)]
  exact ibp (hc z) (coeff_compact hm g _ _ _ _) h.n_smooth _ _ _ _

end Slice
end Curvature.Restart.Exterior
