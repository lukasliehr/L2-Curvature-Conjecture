import Curvature.Exterior.GraphLapse.Coefficients.Basic

/-!
# Products in the drift and potential of the lapse equation

For `st:fd094-1:graph-lapse` work with families of jets at varying
points. The inverse metric has unit weight. Each second form carries
its own copy of the weight b, even if b vanishes.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphLapse.Coefficients

open Angular (Space)
open Parabolic.Graph (Field)
open Einstein (Mat)
open RicciCoordinates (Γ coord)
open Graph (JetBound)
open Sobolev (axis)

variable {ι : Type*} {x : ι → Space} {b : ι → ℝ} {q : ℕ} {h l : ι → Field}

private theorem sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Space → Fin 3 → E}
    (hf : ∀ i, JetBound q x b (fun r y => f r y i)) :
    JetBound q x b (fun r y => ∑ i, f r y i) := by
  simpa only [Fin.sum_univ_three] using ((hf 0).add (hf 1)).add (hf 2)

private theorem neg {f : ι → Space → ℝ} (hf : JetBound q x b f) :
    JetBound q x b (fun r y => -f r y) :=
  hf.post (-ContinuousLinearMap.id ℝ ℝ)

private theorem vector {f : ι → Space → Space}
    (hf : ∀ i, JetBound q x b (fun r y => f r y i)) : JetBound q x b f := by
  have hh : JetBound q x b (fun r y => ∑ i, f r y i • axis i) :=
    sum fun i => (hf i).post ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i))
  exact hh.congr fun _ => .of_forall fun _ => Sobolev.sum_coord_axis _

theorem christoffel (ha : JetBound q x (fun _ => 1) (fun r => A (h r)))
    (hd : JetBound (F := Chart.Lin Space (Mat 3)) q x (fun _ => 1) (fun r => fderiv ℝ (h r))) (k i j : Fin 3) :
    JetBound q x (fun _ => 1) (fun r => Γ (h r) k i j) := by
  have hg (a b c : Fin 3) : JetBound q x (fun _ => 1)
      (fun r y => RicciCoordinates.grad (h r) y a b c) :=
    (hd.const_apply (axis a)).post (coord b c)
  have he (a : Fin 3) : JetBound q x (fun _ => 1)
      (fun r y => RicciCoordinates.L (RicciCoordinates.grad (h r) y) i j a) := by
    simp only [RicciCoordinates.L, sub_eq_add_neg]
    exact ((hg i j a).add (hg j i a)).add (neg (hg a i j))
  have hs : JetBound q x (fun _ => 1) (fun r y =>
      ∑ a, A (h r) y k a * RicciCoordinates.L (RicciCoordinates.grad (h r) y) i j a) :=
    sum fun a => (ha.post (coord k a)).fixed (ContinuousLinearMap.mul ℝ ℝ) (he a)
  exact hs.post (ContinuousLinearMap.mul ℝ ℝ (1/2))

theorem drift (ha : JetBound q x (fun _ => 1) (fun r => A (h r)))
    (hd : JetBound (F := Chart.Lin Space (Mat 3)) q x (fun _ => 1) (fun r => fderiv ℝ (h r))) :
    JetBound q x (fun _ => 1) (fun r => B (h r)) := by
  refine vector fun k => ?_
  simp only [B_apply]
  exact neg (sum fun i => sum fun j =>
    (ha.post (coord i j)).fixed (ContinuousLinearMap.mul ℝ ℝ) (christoffel ha hd k i j))

theorem potential (ha : JetBound q x (fun _ => 1) (fun r => A (h r)))
    (hl : JetBound q x b l) :
    JetBound q x (fun r => b r ^ 2) (fun r => W (h r) (l r)) := by
  let Q := ContinuousLinearMap.mul ℝ ℝ
  have ht (i j k v : Fin 3) : JetBound q x (fun r => b r ^ 2) (fun r y =>
      A (h r) y i k * A (h r) y j v * l r y i j * l r y k v) := by
    have hu := (ha.post (coord i k)).fixed Q (ha.post (coord j v))
    have hh := (hu.scale Q (hl.post (coord i j))).scale Q (hl.post (coord k v))
    simpa only [one_mul, sq] using! hh
  unfold W Einstein.ConstraintFields.normSq
  exact sum fun i => sum fun j => sum fun k => sum fun v => ht i j k v

end Curvature.Exterior.GraphLapse.Coefficients
