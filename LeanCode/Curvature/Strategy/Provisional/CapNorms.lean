import Curvature.Optical.InitialCap.Slab.CapRows

/-!
# The rows of norms on one cap section

For Definition `st:fd152-2:cap-bounds`. All norms use the plane with the induced metric of the
section and the frame `γ^{-1/2}∂_y`. They depend only on the metric and not on the constant of its
comparison with the plane metric. The seven half norms, the norm of `nd` and the heat blocks give
the three cap rows of a sharp prefix.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Initial.Inversion (Seed)
open Optical
open Optical.Bootstrap (CapFields)
open Optical.Bootstrap.CapFields (half)
open Optical.InitialCap (Arrays Section areaNorm fieldNorm heatBlocks pull)

set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {u : Seed} {θ : Sphere} {c K : ℝ} (s : Section u θ c) (R : Arrays) (P : Comparable K)
  (p : Profiles)

/-- The `H^{1/2}(P₀)` and `L²(dA₀) ∩ L⁴(dA₀)` norms of `χ`, `k_P`, `κ`, `ζ`, `d`, `ν`, `d_P log b`,
with the half norm of `κ̄` and the coordinate half norm of `nd`. -/
def capFieldRow : ℝ≥0∞ :=
  fieldNorm P (s.bilinear (R.chi θ)) + fieldNorm P (s.bilinear (R.kP θ)) +
    fieldNorm P (s.covector (R.kappa θ)) + fieldNorm P (s.covector (R.zeta θ)) +
    fieldNorm P (s.scalar (R.d θ)) + fieldNorm P (s.scalar (R.nu θ)) +
    fieldNorm P (s.covector (R.dlogb θ)) +
    (half P (s.covector (R.kappaBar θ)) +
      CutTrace.size (1/2) fun y => R.n (s.X y) * R.d θ (s.X y))

/-- The norms of `Π(d_ωχ[w])Π`, `Π(d_ωζ[w])` and `∇^P(d_ωN[w])`, with the angular derivatives of the
extended tensors at fixed `x`. -/
def capAngularRow (w : planeAt θ) : ℝ≥0∞ :=
  half P (s.bilinear fun x => pull (InitialCap.delta R.chi θ x w) (R.proj θ x)) +
    areaNorm P 2 (s.covector fun x => (InitialCap.delta R.zeta θ x w).comp (R.proj θ x)) +
    areaNorm P 2 (s.covariant P R.g fun x => InitialCap.delta R.N θ x w)

/-- The heat blocks of `d_Pτ` and `μ`, the `L²(dA₀)` norm of `Bb` and the `L⁴(dA₀)` norm of
`Bb - bν`. -/
def capIncomingRow : ℝ≥0∞ :=
  heatBlocks p (Bootstrap.Root.leaf P) (s.covector fun x => R.dP θ x (R.tau θ)) +
    heatBlocks p (Bootstrap.Root.leaf P) (s.scalar (R.M θ)) + areaNorm P 2 (s.scalar (R.H θ)) +
    areaNorm P 4 (s.scalar fun x => R.H θ x - R.b θ x * R.nu θ x)

/-- The rows of the cap bounds on one section, with the plane `P` of its induced metric. The graph
row is `‖γ-I‖_∞ + ‖f-∂_y‖_∞ + ‖D_yγ‖₂ + ‖D_yf‖₂ + ‖Γ‖_{H^{1/2}_y}`. -/
structure FaceCapRows (B : ℝ≥0∞) : Prop where
  graph : Bootstrap.Root.coordinate P ≤ B
  fields : capFieldRow s R P ≤ B
  angular : ∀ w : planeAt θ, ‖w‖ = 1 → capAngularRow s R P w ≤ B
  incoming : capIncomingRow s R P p ≤ B

variable {s R P p} {B B' : ℝ≥0∞}

theorem FaceCapRows.mono (h : FaceCapRows s R P p B) (hB : B ≤ B') : FaceCapRows s R P p B' :=
  ⟨h.graph.trans hB,h.fields.trans hB,fun w hw => (h.angular w hw).trans hB,h.incoming.trans hB⟩

/-- The rows depend only on the metric and not on the comparison constant. -/
theorem FaceCapRows.same {K' : ℝ} {Q : Comparable K'} (h : FaceCapRows s R P p B)
    (hg : P.g = Q.g) : FaceCapRows s R Q p B := by
  rcases P with ⟨h₁,g,h₂,h₃,h₄⟩
  rcases Q with ⟨k₁,g',k₂,k₃,k₄⟩
  change g = g' at hg
  subst hg
  have hh {q : ℕ} (G : Bootstrap.Field q) :
      Planar.fractional (Bootstrap.Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩) (1/2) G =
        Planar.fractional (Bootstrap.Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) (1/2) G :=
    Bootstrap.same_graph (Bootstrap.Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩)
      (Bootstrap.Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) rfl rfl G (1/2)
  have hb {q : ℕ} (G : Bootstrap.Field q) :
      heatBlocks p (Bootstrap.Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩) G =
        heatBlocks p (Bootstrap.Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) G :=
    InitialCap.same_heat p (Bootstrap.Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩)
      (Bootstrap.Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) rfl rfl G
  obtain ⟨r₁,r₂,r₃,r₄⟩ := h
  refine ⟨r₁,?_,fun w hw => ?_,?_⟩
  · simp only [capFieldRow,fieldNorm,half,hh] at r₂ ⊢
    exact r₂
  · have r := r₃ w hw
    simp only [capAngularRow,half,hh] at r ⊢
    exact r
  · simp only [capIncomingRow,hb] at r₄ ⊢
    exact r₄

/-- The three rows of a sharp cap. -/
theorem FaceCapRows.rows {C a : ℝ} (h : FaceCapRows s R P p (ENNReal.ofReal (C*a))) :
    CapFields.Rows P (s.capFields R) p C a := by
  have hh {q : ℕ} (G : Bootstrap.Field q) : half P G ≤ fieldNorm P G := le_self_add
  refine ⟨h.graph,le_trans ?_ h.fields,le_trans ?_ h.incoming⟩
  · have h₁ : half P (s.bilinear (R.chi θ)) + half P (s.bilinear (R.kP θ)) +
        half P (s.covector (R.kappa θ)) + half P (s.covector (R.zeta θ)) +
        half P (s.scalar (R.d θ)) + half P (s.covector (R.dlogb θ)) ≤
        fieldNorm P (s.bilinear (R.chi θ)) + fieldNorm P (s.bilinear (R.kP θ)) +
        fieldNorm P (s.covector (R.kappa θ)) + fieldNorm P (s.covector (R.zeta θ)) +
        fieldNorm P (s.scalar (R.d θ)) + fieldNorm P (s.scalar (R.nu θ)) +
        fieldNorm P (s.covector (R.dlogb θ)) :=
      add_le_add ((add_le_add (add_le_add (add_le_add (add_le_add (hh _) (hh _)) (hh _)) (hh _))
        (hh _)).trans le_self_add) (hh _)
    refine le_trans (le_of_eq ?_) (add_le_add_left h₁ _)
    change half P (s.bilinear (R.chi θ)) + half P (s.bilinear (R.kP θ)) +
      half P (s.covector (R.kappa θ)) + half P (s.covector (R.kappaBar θ)) +
      half P (s.covector (R.zeta θ)) + half P (s.scalar (R.d θ)) + half P (s.covector (R.dlogb θ)) +
      CutTrace.size (1/2) (fun y => R.n (s.X y) * R.d θ (s.X y)) = _
    abel
  · exact le_self_add.trans le_self_add

end Curvature.Strategy.Provisional
