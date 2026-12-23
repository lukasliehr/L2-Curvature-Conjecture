import Curvature.Optical.Buffer.Prepared

/-!
# The seed and the partner of a prepared buffer

For `st:fm093-2:prepared-buffer`. The data of the definition determine the following. The partner
`u₊` is a smooth decreasing phase. The initial value of `u₋` is the selected seed for every choice
of rotations, it is the cut off inverse of the optical graph, and it is affine for `|x| ≥ 3/2`. At
size zero the initial pair and the auxiliary pair are `(I,0)` and the seed is `x·ω` everywhere.
-/

open Set Manifold MeasureTheory Matrix
open scoped Curvature.Optical.Slab ContDiff Manifold Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer.PreparedBuffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Model)
open Initial.StripSelection (Frame)
open Initial.Continuity (box)
open Parabolic.Graph (Label Φ)
open Weighted (vol)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀)

include D in
theorem η_mem : η ∈ Icc (0:ℝ) 1 := ⟨D.η_nonneg,D.η_le.trans P.ηE_le_one⟩

/-- The partner `u₊` is smooth up to both caps. -/
theorem plus_smooth : Slab.SmoothParam Model (Icc 0 S) D.plus := D.partner_smooth D.pair

/-- The partner is a decreasing phase, `Tu₊ = -|∇u₊| < 0`. -/
theorem plus_phase {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    D.slab.rate (t,x) (fun q => D.plus (q.1,q.2,θ)) =
      -D.slab.length (t,x) (D.slab.grad (t,x) fun q => D.plus (q.1,q.2,θ)) ∧
    D.slab.rate (t,x) (fun q => D.plus (q.1,q.2,θ)) < 0 := D.partner_phase D.pair ht x θ

/-- The initial phase is the selected seed for every choice of rotations. -/
theorem seed_eq (F : Frame) (x : Space) (θ : Sphere) :
    D.u (0,x,θ) = P.seed.U D.cap D.cap_size F (x,θ) := by
  rw [D.seed₀,P.seed.independent D.cap D.cap_size Frame.standard F]

/-- The initial phase is `x·ω + φ(x)(uᵃ(x,ω) - x·ω)` for the inverse `uᵃ` of the optical graph. -/
theorem seed_formula (F : Frame) (x : Space) (θ : Sphere) : D.u (0,x,θ) = ⟪x,θ.val⟫ +
    P.seed.spatial.φ x * ((P.seed.graph D.cap D.cap_size F).u (x,θ) - ⟪x,θ.val⟫) :=
  (D.seed_eq F x θ).trans (P.seed.formula D.cap D.cap_size F x θ)

/-- `uᵃ(Q_ω(y,f_ω(s,y)),ω) = s` on the box `-2 < s < 2`. -/
theorem seed_inverse (F : Frame) (θ : Sphere) {z : Label} (hz : z ∈ box 2) :
    (P.seed.graph D.cap D.cap_size F).u
      (euclideanOperator (F.Q θ) (Φ ((P.seed.graph D.cap D.cap_size F).f θ) z),θ) = z.1 :=
  P.seed.inverse D.cap D.cap_size F θ hz

/-- The affine identity `U₀(x,ω) = x·ω`, at every size and for all directions. -/
theorem seed_affine {x : Space} (hx : 3/2 ≤ ‖x‖) (θ : Sphere) : D.u (0,x,θ) = ⟪x,θ.val⟫ :=
  (D.seed₀ x θ).trans (P.seed.exterior D.cap D.cap_size Frame.standard hx θ)

/-- The number `a` is the sum of the two norms of the cap input on the unit ball and satisfies
`0 ≤ a ≤ min(η₁,ε_g)`. -/
theorem size_spec : D.cap.d.η =
      Initial.Cap.integer (vol (Extension.Classical.B 1)) 2
        (fun x => D.cap.d.g x - Extension.Classical.eSym) +
      Initial.Cap.integer (vol (Extension.Classical.B 1)) 1 D.cap.d.k ∧
    D.cap.d.η.toReal ∈ Icc 0 (min p.η₁ P.seed.threshold) :=
  ⟨Initial.Cap.input_size D.cap,ENNReal.toReal_nonneg,le_min D.cap.small_real D.cap_size⟩

/-- The initial pair in the normal labels `x = X/4` and the auxiliary pair built from it. -/
theorem cap_pair (x : Space) :
    coefMatrix (D.slab.slice (0,x)) = D.cap.g₀ ((4:ℝ) • x) ∧
    coefMatrix (D.slab.k (0,x)) = (4:ℝ) • D.cap.k₀ ((4:ℝ) • x) ∧
    D.cap.g x = 1 + p.cut.χ ((4:ℝ) • x) • (coefMatrix (D.slab.slice (0,x)) - 1) ∧
    D.cap.k x = Extension.Classical.project (D.cap.g x)
      (p.cut.χ ((4:ℝ) • x) • coefMatrix (D.slab.k (0,x))) := by
  rw [D.metric₀,D.second₀]
  exact Initial.Cap.fields D.cap x

/-- At size zero both pairs are `(I,0)` and the seed is `x·ω` everywhere. -/
theorem size_zero (hz : D.cap.d.η.toReal = 0) (x : Space) :
    (coefMatrix (D.slab.slice (0,x)) = 1 ∧ coefMatrix (D.slab.k (0,x)) = 0) ∧
    (D.cap.g x = 1 ∧ D.cap.k x = 0) ∧ ∀ θ : Sphere, D.u (0,x,θ) = ⟪x,θ.val⟫ := by
  obtain ⟨h1,h2,h3,h4⟩ := cap_zero P.seed D.cap hz
  refine ⟨⟨(D.metric₀ x).trans (congrFun h1 x),(D.second₀ x).trans (congrFun h2 x)⟩,
    ⟨congrFun h3 x,congrFun h4 x⟩,fun θ => ?_⟩
  rw [D.seed₀,(P.seed.affine D.cap D.cap_size Frame.standard hz).2]
  rfl

/-- The full arrays of connection coefficients satisfy the bound of a buffer input. -/
theorem total_le : ⨆ t ∈ Icc 0 S, D.frame.total t ≤ ENNReal.ofReal (2*√2*η) :=
  iSup₂_le fun _ ht => D.small.total_le ht

end Curvature.Optical.Buffer.PreparedBuffer
