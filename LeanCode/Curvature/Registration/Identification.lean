import Curvature.Registration.Identification.Line
import Curvature.Registration.Scalar.Uniqueness

/-!
# Identification on a normal segment

Both clauses of `st:registration:identification`. The pullback identity
and all tilt conditions are imposed only near or along the open segment.
The linear comparison with the registered position requires no tilt.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Identification

open Scalar (Target LineAt LinearAt)
open Chart (Form IsMetricOn christoffel)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,Target)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {Z : M → Target} {G : Target → Form Target}
    {V U₁ : Set Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {u s r : ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    [IsManifold I ∞ M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {T : ℝ} {γ : BilinearField S N} {x : N}
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Temporal.Leaf J t s)]
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)
    {A ν : Target → Target}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}


include hs

theorem identify_linear (hG : IsMetricOn G V) (hV : U₁ ⊆ V) (he : EqOn B (christoffel G) U₁)
    (hB : ContDiff ℝ ∞ B) (hb : ∃ C : ℝ, ∀ y, ‖B y‖ ≤ C)
    (hu : u < s) (hsub : Icc u s ⊆ J.carrier)
    (hline : ∀ τ ∈ Icc u s, LineAt h.space.slab.metric.toSmoothMetric t (fun r => F (r,x))
      (fun r => Y (F (r,x))) (fun r => L (F (r,x))) A B (Icc u s) τ)
    (hY : ∀ τ ∈ Icc u s, SmoothAt I Y (F (τ,x)))
    (hi : ∀ τ ∈ Ioo u s, IsometryAt I g G U₁ Y (F (τ,x)))
    (hl : mvfderiv I Y (F (s,x)) = L (F (s,x))) :
    ∀ τ ∈ Icc u s, mvfderiv I Y (F (τ,x)) = L (F (τ,x)) := by
  refine Scalar.fixed_line_unique (x := x)
    (L := fun τ => mvfderiv I Y (F (τ,x))) (L' := fun τ => L (F (τ,x)))
    hs.1 h.interval h.lt hB hb hsub (image_smooth h hs hsub hY)
    (v := fun τ => mvfderiv I Y (F (τ,x)) (normalVelocity I g t (F (τ,x))))
    (fun τ hτ => image_derivative h hsub hτ (hY τ hτ))
    (fun _ hτ => linear_at h hG hV he hB.continuous hu hsub hY hi hτ) ?_
    (right_mem_Icc.mpr hu.le) hl
  intro τ hτ
  have hd := image_derivative h hsub hτ (hY τ hτ)
  have heq := (hd.derivWithin (uniqueDiffOn_Icc hu _ hτ)).symm.trans
    ((hline τ hτ).1.derivWithin (uniqueDiffOn_Icc hu _ hτ))
  rw [heq]
  exact (hline τ hτ).2

theorem identify_pair (hG : IsMetricOn G V) (hV : U₁ ⊆ V) (he : EqOn B (christoffel G) U₁)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (ha : ∃ C : ℝ, ∀ y, ‖A y‖ ≤ C) (hb : ∃ C : ℝ, ∀ y, ‖B y‖ ≤ C)
    (hfix : ∀ y ∈ U₁, ∀ w, G y w w = -1 → G y w (ν y) ≤ 0 → -G y w (ν y) ≤ 5 → A w = w)
    (hu : u < s) (hsub : Icc u s ⊆ J.carrier)
    (hline : ∀ τ ∈ Icc u s, LineAt h.space.slab.metric.toSmoothMetric t (fun r => F (r,x))
      (fun r => Y (F (r,x))) (fun r => L (F (r,x))) A B (Icc u s) τ)
    (hZ : ∀ τ ∈ Icc u s, SmoothAt I Z (F (τ,x)))
    (hi : ∀ τ ∈ Ioo u s, IsometryAt I g G U₁ Z (F (τ,x)))
    (hfuture : ∀ τ ∈ Ioo u s, G (Z (F (τ,x)))
      (mvfderiv I Z (F (τ,x)) (normal I g t (F (τ,x)))) (ν (Z (F (τ,x)))) ≤ 0)
    (htilt : ∀ τ ∈ Ioo u s, -G (Z (F (τ,x)))
      (mvfderiv I Z (F (τ,x)) (normal I g t (F (τ,x)))) (ν (Z (F (τ,x)))) ≤ 5)
    (hy : Z (F (s,x)) = Y (F (s,x))) (hl : mvfderiv I Z (F (s,x)) = L (F (s,x))) :
    ∀ τ ∈ Icc u s, Z (F (τ,x)) = Y (F (τ,x)) ∧ mvfderiv I Z (F (τ,x)) = L (F (τ,x)) :=
  Scalar.line_unique (x := x) (Y := fun τ => Z (F (τ,x))) (Y' := fun τ => Y (F (τ,x)))
    (L := fun τ => mvfderiv I Z (F (τ,x))) (L' := fun τ => L (F (τ,x)))
    hs.1 h.interval h.lt hA hB ha hb hsub
    (fun _ hτ => line_at h hs hG hV he hA.continuous hB.continuous hfix hu hsub hZ hi hfuture htilt hτ)
    hline (right_mem_Icc.mpr hu.le) hy hl

end Curvature.Registration.Identification
