import Curvature.Initial.SelectedPerturbation.Round

/-!
# Reflection preserves the angular square sum

Take an orthonormal basis of the opposite plane with identical
ambient entries. Compare each squared directional derivative in
these two bases, then return to the designated basis by invariance.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (Frame frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

private theorem transport {P Q : Submodule ℝ Space} (he : P = Q)
    (b : OrthonormalBasis (Fin 2) ℝ P) :
    ∃ c : OrthonormalBasis (Fin 2) ℝ Q,
      (fun i => (c i).val) = (fun i => (b i).val) := by
  subst Q
  exact ⟨b,rfl⟩

private theorem squares (n : ℕ) (u v : ℝ) (h : u = (-1:ℝ)^(n+1) * v) : u^2 = v^2 := by
  rw [h,mul_pow,pow_right_comm]
  norm_num

private theorem reflection_sq (hf : Regular f) (w : Sphere) (l : List Space) :
    directional l (reflect f ∘ radial) w.val ^ 2 = directional l (f ∘ radial) (-w).val ^ 2 :=
  squares l.length _ _ (reflected_dir hf _ (ne_zero_of_mem_unit_sphere w))

private theorem frame_sq (hf : Regular f) (b : Frame w) (c : Frame (-w))
    (he : Cap.Outer.angleSlot c = Cap.Outer.angleSlot b) (hj : j ≤ 2) (t : Fin j → Fin 2) :
    test (reflect f) b t ^ 2 = test f c t ^ 2 := by
  rw [test_eq (reflected hf) b t hj,test_eq hf c t hj,he]
  exact reflection_sq hf w _

theorem reflected_size (hf : Regular f) (w : Sphere) (hj : j ≤ 2) :
    size (reflect f) j w = size f j (-w) := by
  obtain ⟨b,hb⟩ := transport (SignedChart.plane_neg w).symm (frame w)
  refine Eq.trans ?_ (Coercivity.size_frame f j b).symm
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun t _ => frame_sq hf (frame w) b hb hj t)

end Curvature.Initial.SelectedPerturbation
