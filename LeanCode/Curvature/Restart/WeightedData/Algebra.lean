import Curvature.Restart.WeightedData.Rates

/-!
# Principal terms in the spatial energy

Use symmetry of K in its tensor slots, not the labelling slot.
The two gauge derivatives then give the same contraction.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def gradV (g : X → Mat) (n : X → ℝ) (x : X) : Array3 :=
  WithLp.toLp 2 fun z => part z.2.1 (V g n z.1 z.2.2) x

def transpose3 (P : Array3) : Array3 :=
  WithLp.toLp 2 fun z => P (z.1,z.2.2,z.2.1)

def gradK (g : X → Mat) (n : X → ℝ) (x : X) : Array3 :=
  WithLp.toLp 2 fun z =>
    -n x * (∑ r, ∑ t, (g x)⁻¹ r t * part r (H g z.1 t z.2.1 z.2.2) x)

def gradH (k : X → Mat) (n : X → ℝ) (x : X) : Array4 :=
  WithLp.toLp 2 fun z => -n x * part z.2.1 (K k z.1 z.2.2.1 z.2.2.2) x

theorem pairK_add (a : Mat) (P Q R : Array3) :
    pairK a P (Q + R) = pairK a P Q + pairK a P R := by
  simp only [pairK,PiLp.add_apply,mul_add,Finset.sum_add_distrib]

theorem pairH_add (a : Mat) (P Q R : Array4) :
    pairH a (P + Q) R = pairH a P R + pairH a Q R := by
  simp only [pairH,PiLp.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem pairK_transpose (a : Mat) (P Q : Array3) :
    pairK a (transpose3 P) (transpose3 Q) = pairK a P Q := by
  unfold pairK
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [transpose3,WithLp.ofLp_toLp]
  ring

def waveMain (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, ∑ r, ∑ t,
    (-2 * (coeff g m i j l d x * n x * (g x)⁻¹ r t)) *
      (K k p i j x * part r (H g p t l d) x + part r (K k p i j) x * H g p t l d x)

def gaugeMain (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, 4 * coeff g m i j l d x * K k p l d x * part i (V g n p j) x

theorem waveMain_eq (g k : X → Mat) (n m : X → ℝ) (x : X) :
    waveMain g k n m x = m x ^ 2 *
      (2 * pairK (g x)⁻¹ (Karray k x) (gradK g n x) +
        2 * pairH (g x)⁻¹ (gradH k n x) (Harray g x)) := by
  simp only [waveMain,pairK,pairH,gradK,gradH,Harray,Karray,WithLp.ofLp_toLp,
    Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
  repeat' refine Finset.sum_congr rfl fun _ _ => ?_
  unfold coeff
  ring

theorem gaugeMain_eq (g k : X → Mat) (n m : X → ℝ) (x : X) :
    gaugeMain g k n m x = m x ^ 2 * (4 * pairK (g x)⁻¹ (gradV g n x) (Karray k x)) := by
  simp only [gaugeMain,pairK,gradV,Karray,WithLp.ofLp_toLp,Finset.mul_sum]
  repeat' refine Finset.sum_congr rfl fun _ _ => ?_
  unfold coeff
  ring

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h


theorem transpose_K (hx : x ∈ exterior R) : transpose3 (Karray k x) = Karray k x := by
  apply PiLp.ext
  rintro ⟨p,i,j⟩
  exact Transport.part_congr hx (f := fun y => k y j i) (h := fun y => k y i j)
    (fun y hy => (h.symm y hy).apply i j) p

theorem gauge_pair (hx : x ∈ exterior R) :
    pairK (g x)⁻¹ (Karray k x) (transpose3 (gradV g n x)) =
      pairK (g x)⁻¹ (Karray k x) (gradV g n x) := by
  have he := pairK_transpose (g x)⁻¹ (Karray k x) (gradV g n x)
  rwa [h.transpose_K hx] at he

theorem principal_terms (hx : x ∈ exterior R) (m : X → ℝ) :
    m x ^ 2 * (2 * pairK (g x)⁻¹ (Karray k x) (velocityK g k n x) +
      2 * pairH (g x)⁻¹ (velocityH k n x) (Harray g x)) =
      waveMain g k n m x + gaugeMain g k n m x + m x ^ 2 *
        (2 * pairK (g x)⁻¹ (Karray k x) (Garray g k n x) +
          2 * pairH (g x)⁻¹ (Farray k n x) (Harray g x)) := by
  have he : velocityK g k n x = gradK g n x + gradV g n x + transpose3 (gradV g n x) +
      Garray g k n x := rfl
  have hf : velocityH k n x = gradH k n x + Farray k n x := rfl
  rw [he,hf,pairK_add,pairK_add,pairK_add,pairH_add,h.gauge_pair hx,waveMain_eq,gaugeMain_eq,
    pairK_symm ((h.metric.symmetric x hx).inv) (gradV g n x)]
  ring

end Slice
end Curvature.Restart.Exterior
