import Curvature.Aggregation.SignedPrefix.Basic
import Curvature.Extension.Reference

/-!
# The signed cap and the glued seed of a prefix

Definition `st:zp-s136:signed-prefix`, the initial data. For either sign the pair `(g_in,qk_in)` is
smooth on the same open set, satisfies the three vacuum constraints and has the same Cartesian size
`ε ≤ min(η₁,ε_g)`, `ε < δ_*`. The selected joined metric is complete for its length distance. The
physical and auxiliary pairs in `x = X/4`, the inverse of the rotated auxiliary graph and the glued
seed are the ones of the definition, and both increasing branches start from this seed.
-/

open Filter Metric Set Manifold Matrix
open scoped ContDiff Manifold Matrix.Norms.Frobenius RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Extension.Classical (matrixField project)
open Initial Initial.Annulus Initial.Annulus.Defects
open Optical.NormalData (Sign plus minus)
open Parabolic.Graph (Ambient Plane Φ)
open RicciCoordinates (axis field form)
open Strategy.Selected (joined signed signed_entries signed_input signed_size)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Both signed inputs are admissible. The input of the sign `s` has the same open set, metric and
size and the second form `s k_in`. It is smooth on this set and satisfies the three constraints. -/
theorem signed_admissible (I : CutoffInput p) (s : Sign) :
    let J := (signed I s).d
    (J.domain = I.d.domain ∧ J.g = I.d.g ∧ J.k = s.val • I.d.k ∧ J.η = I.d.η) ∧
    closedBall (0 : Extension.Classical.X) 1 ⊆ J.domain ∧
    ContDiffOn ℝ ∞ J.g J.domain ∧ ContDiffOn ℝ ∞ J.k J.domain ∧
    ∀ x ∈ (J.domain : Set Extension.Classical.X), (matrixField J.g x).PosDef ∧
      Chart.metricTrace (field (matrixField J.g)) (field (matrixField J.k)) x = 0 ∧
      (∀ j, (∑ i, ∑ l, (matrixField J.g x)⁻¹ i l * Chart.formD (field (matrixField J.g))
        (field (matrixField J.k)) x (axis i) (axis l) (axis j)) = 0) ∧
      Chart.scalarCurvature (field (matrixField J.g)) x =
        Einstein.ConstraintFields.normSq (matrixField J.g) (matrixField J.k) x := by
  intro J
  obtain ⟨h1,h2,h3⟩ := signed_input I s
  exact ⟨⟨h1,h2,h3,signed_size I s⟩,J.contains,J.metric,J.second,fun x hx =>
    ⟨J.positive x hx,J.maximal x hx,J.momentum x hx,J.hamiltonian x hx⟩⟩

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The size `ε = ‖g_in - I‖_{H²(B₁)} + ‖k_in‖_{H¹(B₁)}` in the original Cartesian labels. -/
def inputSize : ℝ := X.cap.d.η.toReal

/-- The signed input `(g_in,qk_in)`, which is used for the cap and the seed. -/
abbrev signedCap : CutoffInput p := signed X.cap X.q

theorem signedCap_le : X.signedCap.d.η.toReal ≤ C.preparation.threshold :=
  signed_threshold X.threshold X.q

/-- The seed `U` of the signed input. -/
def U : Ambient × Sphere → ℝ := C.preparation.U X.signedCap X.signedCap_le

/-- The size in the completed Cartesian norms on the unit ball and its three bounds. -/
theorem inputSize_spec : ENNReal.ofReal X.inputSize =
      Cap.integer (Weighted.vol (Extension.Classical.B 1)) 2
        (fun x => X.cap.d.g x - Extension.Classical.eSym) +
      Cap.integer (Weighted.vol (Extension.Classical.B 1)) 1 X.cap.d.k ∧
    X.inputSize ≤ min p.η₁ C.preparation.threshold ∧ X.inputSize < A.δ_star ∧
    X.signedCap.d.η.toReal = X.inputSize := by
  obtain ⟨h1,h2⟩ := Strategy.Provisional.input_size X.cap
  have h3 : X.cap.d.η ≠ ⊤ := X.cap.strict.ne_top
  refine ⟨(ENNReal.ofReal_toReal h3).trans h1,le_min h2 X.threshold,?_,?_⟩
  · exact (ENNReal.toReal_lt_toReal h3 ENNReal.ofReal_ne_top).mpr X.cap.strict |>.trans_eq
      (ENNReal.toReal_ofReal A.δ_star_range.1.le)
  · rw [signedCap,signed_size]
    rfl

/-- The selected joined metric is complete for its length distance, for either sign. -/
theorem extension_complete (s : Sign) :
    (joined (signed X.cap s)).metric.LengthComplete := (joined (signed X.cap s)).length_complete

/-- The physical pair `(g_o(4x),4qk_o(4x))` and the auxiliary pair in the normalized labels. -/
theorem normalized (x : Ambient) :
    X.signedCap.h x = matrixField (joined X.cap).g ((4:ℝ) • x) ∧
    X.signedCap.l x = (4 * X.q.val) • matrixField (joined X.cap).k ((4:ℝ) • x) ∧
    X.signedCap.g x = 1 + p.cut.χ ((4:ℝ) • x) • (X.signedCap.h x - 1) ∧
    X.signedCap.k x = project (X.signedCap.g x) (p.cut.χ ((4:ℝ) • x) • X.signedCap.l x) := by
  obtain ⟨h1,h2,h3,h4⟩ := signed_entries X.cap X.q x
  exact ⟨h1,h2,by rw [h1]; exact h3,by rw [h2]; exact h4⟩

/-- The initial metric, second form and phases of the slab in the normalized labels. Here
`k(X,Y) = -g(D_XT,Y)`, and both increasing branches start from the seed. -/
theorem initial_fields :
    (∀ x : Space, X.datum.slab.h 0 x = form (X.signedCap.h x)) ∧
    (∀ x u v : Space, X.datum.slab.k (0,x) u v = form (X.signedCap.l x) u v) ∧
    (∀ (y : ℝ × Space) (u v : Space), X.datum.slab.k y u v =
      -X.datum.slab.metric y (X.datum.slab.cov y X.datum.slab.T (0,u)) (0,v)) ∧
    (∀ (x : Space) (w : Sphere), X.datum.u minus (0,x,w) = X.U (x,w)) ∧
    (∀ (x : Space) (w : Sphere), X.datum.u plus (0,x,w) = -X.U (x,-w)) ∧
    ∀ (x : Space) (w : Sphere), X.phase.u (0,x,w) = X.U (x,w) :=
  ⟨X.initial.metric,X.initial.second,fun _ _ _ => rfl,X.initial.incoming,X.initial.outgoing,
    fun x w => increasing_initial X.datum X.initial X.branch x w⟩

/-- The choices behind the seed. Here `C_p ≥ √2 C_data`, one strip improvement witness is fixed at
`C_p` and `ε_g = min(ε_L,1,ε_*/(3C_p))`. For `ε > 0` the auxiliary pair satisfies (A1) at `C_p` with
the size `ε`, for `ε = 0` the inverse of its graph is affine. -/
theorem seed_input :
    let P := C.preparation.seed.strip
    √2 * P.Cdata ≤ P.Cp ∧ Improvement.Witness p P.Cp P.D₀ P.CL P.CG P.εL ∧
    C.preparation.threshold =
      min P.εL (min 1 (Parabolic.Continuation.Threshold.ε / (3 * P.Cp))) ∧
    (0 < X.inputSize →
      Initial.Continuity.Prepared P.Cp X.inputSize X.signedCap.g X.signedCap.k) ∧
    (X.inputSize = 0 → (C.preparation.seed.graph X.signedCap X.signedCap_le
      C.preparation.basis).u = Inversion.flat) := by
  intro P
  obtain ⟨-,h1,h2,h3,-⟩ := C.preparation.choices
  have h4 := X.inputSize_spec.2.2.2
  refine ⟨h1.2.1,h2,h3,fun h => ?_,fun h => ?_⟩
  · have h5 := C.preparation.seed.prepared X.signedCap X.signedCap_le (h4.symm ▸ h)
    rw [h4] at h5
    exact h5
  · exact C.preparation.seed.affine_inverse X.signedCap X.signedCap_le _ (h4.trans h)

/-- The seed. In the chosen orthonormal basis of `ω^⊥` the height `f_ω` solves the graph equation
of the rotated auxiliary pair, the function `uᵃ` inverts the graph point on the open strip, the
strip contains the ball of radius `7/4`, and `φ` glues it to the affine phase, whose correction
vanishes for `|x| ≥ 3/2`. At size zero the seed is affine. -/
theorem seed :
    let F := C.preparation.seed.graph X.signedCap X.signedCap_le C.preparation.basis
    let φ := C.preparation.seed.spatial.φ
    (∀ w, (F.Q w)ᵀ * F.Q w = 1 ∧ euclideanOperator (F.Q w) (Sobolev.axis 2) = w.val ∧
      ∃ (T : WithTop ℝ) (G : Continuity.Incoming (Local.rotate (F.Q w) X.signedCap.g)
        (Local.rotate (F.Q w) X.signedCap.k) T), ((2:ℝ) : WithTop ℝ) < T ∧
          F.f w = G.solution.f) ∧
    (∀ w, ∀ s ∈ Ioo (-2:ℝ) 2, ∀ y : Plane,
      F.u (euclideanOperator (F.Q w) (Φ (F.f w) (s,y)),w) = s) ∧
    (∀ w, ball (0 : Ambient) (7/4) ⊆ F.inside w) ∧ tsupport φ ⊆ closedBall 0 (3/2) ∧
    (∀ x w, X.U (x,w) = ⟪x,w.val⟫ + φ x * (F.u (x,w) - ⟪x,w.val⟫)) ∧
    (∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, X.U (x,w) = ⟪x,w.val⟫) ∧
    ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ X.U ∧
    (X.inputSize = 0 → ∀ x w, X.U (x,w) = ⟪x,w.val⟫) := by
  intro F φ
  obtain ⟨h1,-,-,-,h2,h3,h4,h5⟩ := Optical.InitialCap.preparation_graph C.preparation.seed
    X.signedCap X.signedCap_le C.preparation.basis
  refine ⟨fun w => ?_,fun w s hs y => h2 w (s,y) ⟨⟨hs.1.le,hs.2.le⟩,mem_univ _⟩,
    fun w => C.preparation.seed.margin X.signedCap X.signedCap_le C.preparation.basis w,
    C.preparation.seed.spatial.support,h3,h4,h5,fun hz x w => ?_⟩
  · obtain ⟨h6,h7,T,G,hT,hG,-⟩ := h1 w
    exact ⟨F.orthogonal w,h7,T,G,hT,hG⟩
  · exact C.preparation.U_zero X.signedCap X.signedCap_le
      (X.inputSize_spec.2.2.2.trans hz) x w

end SignedPrefix

end Curvature.Aggregation
