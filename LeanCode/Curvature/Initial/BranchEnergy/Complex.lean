import Curvature.Initial.BranchEnergy.Coefficients

/-!
# The divergence estimate for complex paths

The path of the product needs only its values and its H³
regularity. Its time derivative is identified on the closed interval
by differentiating the pointwise evaluations.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Field)
open BranchProducts (cost part_smooth)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

variable {r σ : ℝ} {K dK : MatrixField} {p q g : ℝ → Field} {f : RowField}
    {P G : Path r} {F W : Fin 2 → Path r}

def PDE (r : ℝ) (p q g : ℝ → Field) (f : RowField) (K : MatrixField) : Prop :=
  ∀ t ∈ I r, ∀ y, q t y - ∑ i, part i (part i (p t)) y =
    (∑ i, part i (product (K i) p t + f i t) y) + g t y

theorem row (hr : -2 < r) (hp : Jet P p) (hd : Rate p q r)
    (sq : ∀ t ∈ I r, ContDiff ℝ ∞ (q t)) (hk : Coefficients r K dK σ)
    (hw : ∀ i, Jet (W i) (product (K i) p)) (i : Fin 2) :
    Path.Row (W i) P (cost * σ) := by
  have he (t : ℝ) (ht : t ∈ I r) :=
    BranchProducts.row (hp.rep t ht) (hp.rate hr hd ht)
      ((hw i).rep t ht) ((hw i).rate hr (hp.product_rate hr hd sq (hk.jet i)) ht)
      (hp.smooth t ht) (sq t ht) (fun j => hk.second i j ht) (fun j => hk.cost_le i j ht)
      (fun j => hk.rate_mem i j ht) (fun j => hk.rate_le i j ht) hk.nonneg
      (fun _ => rfl) (fun _ => rfl)
  exact ⟨fun t ht => (he t ht).1,fun t ht => (he t ht).2.1,fun t ht => (he t ht).2.2⟩

theorem complex (hr : -1 ≤ r) (ht : r ≤ 2) (hp : Jet P p) (hd : Rate p q r)
    (sq : ∀ t ∈ I r, ContDiff ℝ ∞ (q t)) (hg : Jet G g)
    (hf : ∀ i, Jet (F i) (f i)) (hw : ∀ i, Jet (W i) (product (K i) p))
    (hk : Coefficients r K dK σ) (hs : σ ≤ threshold)
    (hp₀ : ∀ y, p (-2) y = 0) (hf₀ : ∀ i y, f i (-2) y = 0)
    (he : PDE r p q g f K) : P.Z ≤ constant * (Path.flux F + G.bulk (-1/2)) := by
  have hr' : -2 < r := by linarith
  have h₀ : -2 ∈ I r := left_mem_Icc.mpr hr'.le
  have hP := rep_zero (hp.rep _ h₀) hp₀
  have hF (i) := rep_zero ((hf i).rep _ h₀) (hf₀ i)
  have hW (i) : (W i).val (-2) = 0 := by
    refine rep_zero ((hw i).rep _ h₀) fun y => ?_
    have hz : p (-2) = fun _ => 0 := funext hp₀
    simp [product,hz,part]
  refine P.estimate G F W hr ht hP hF hW ?_ hk.nonneg hs (row hr' hp hd sq hk hw)
  intro t h
  exact equation (hp.rep t h) (hp.rate hr' hd h) (hg.rep t h) (fun i => (hf i).rep t h)
    (fun i => (hw i).rep t h) (hp.smooth t h) (fun i => (hf i).smooth t h)
    (fun i => (hw i).smooth t h) (he t h)

end Curvature.Initial.BranchEnergy
