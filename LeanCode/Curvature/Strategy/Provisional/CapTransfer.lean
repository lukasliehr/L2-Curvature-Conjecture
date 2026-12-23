import Curvature.Optical.InitialCap.Slab.Lengths
import Curvature.Strategy.Provisional.CapEvolution
import Curvature.Strategy.Provisional.CapNorms

/-!
# Cap norms at the angle of the seed

For Lemma `st:fd152-2:cap-traces`. At time zero the face `{v_σ = c}` at the angle ω is the level
`-c` of the seed at the angle `-σω`, with the same graph parametrization. The map `ω ↦ -σω` has the
differential `e ↦ -σe`, which is an isometry of the tangent planes, and it commutes with the round
Hessian. Hence the rows of norms of the physical cap at `-σω` are those of the signed phase at ω.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Initial
open Initial.Inversion (Seed)
open Optical
open Optical.InitialCap (Arrays Section Expansion areaNorm fieldNorm heatBlocks pull turnPlane
  turnPlane_val d_antipode H_antipode angle_linear form_matrix)
open Optical.NormalData (Sign plus minus signs)

set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-! ### Levels of the negated seed -/

/-- A level of a phase is a level of the negated phase in the same or the opposite direction. -/
theorem exists_reflected {u u' : Seed} {θ w' : Sphere} {c : ℝ} (S : Section u θ c)
    (hu : ∀ x, u' (x,w') = -u (x,θ)) (hw : w' = θ ∨ w' = -θ) :
    ∃ S₀ : Section u' w' (-c), S₀.X = S.X := by
  rcases hw with hw | hw
  · subst hw
    refine ⟨⟨S.Q,S.orthogonal,S.vertical,S.f,S.smooth,?_,fun x hx => ?_⟩,rfl⟩
    · refine S.level.trans (Set.ext fun x => ?_)
      rw [mem_setOf_eq,mem_setOf_eq,hu,neg_inj]
    · have hd : Dx u' w' x = -Dx u w' x := by
        change fderiv ℝ (fun y => u' (y,w')) x = _
        rw [funext hu]
        exact fderiv_fun_neg
      rw [hd,neg_ne_zero]
      rw [hu,neg_inj] at hx
      exact S.regular x hx
  · exact ⟨S.flip hu hw rfl,S.flip_X hu hw rfl⟩

/-! ### Angular derivatives in the angle of the seed -/

theorem seedArgument_plane (σ : Sign) (θ : Sphere) : planeAt (seedArgument σ θ) = planeAt θ := by
  rcases signs σ with rfl | rfl
  · rw [seedArgument_plus,SignedChart.plane_neg]
  · rw [seedArgument_minus]

/-- The differential `e ↦ -σe` of `ω ↦ -σω`. -/
def turnAngle (σ : Sign) (θ : Sphere) (e : planeAt θ) : planeAt (seedArgument σ θ) :=
  ⟨-(σ.val • e.val),(seedArgument_plane σ θ).symm ▸
    (planeAt θ).neg_mem ((planeAt θ).smul_mem _ e.property)⟩

theorem turnAngle_norm (σ : Sign) (θ : Sphere) (e : planeAt θ) : ‖turnAngle σ θ e‖ = ‖e‖ := by
  change ‖-(σ.val • e.val)‖ = ‖e.val‖
  rw [norm_neg,norm_smul,Real.norm_eq_abs,Dispersive.Rays.TransportedDatum.sign_abs,one_mul]

section Angle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Sphere → E) (σ : Sign)
  (θ : Sphere)

theorem d_turned (e : planeAt θ) : AngularChain.d (fun q => z (seedArgument σ q)) θ e =
    AngularChain.d z (seedArgument σ θ) (turnAngle σ θ e) := by
  rcases signs σ with rfl | rfl
  · have h := d_antipode z θ e
    rw [show (fun q => z (seedArgument plus q)) = fun q => z (-q) from
      funext fun q => congrArg z (seedArgument_plus q),h,AngularChain.d,AngularChain.d,
      turnPlane_val]
    change _ = fderiv ℝ (z ∘ Coercivity.radial) (seedArgument plus θ).val (-((1:ℝ) • e.val))
    rw [seedArgument_plus,one_smul,map_neg]
  · rw [show (fun q => z (seedArgument minus q)) = z from
      funext fun q => congrArg z (seedArgument_minus q),AngularChain.d,AngularChain.d]
    change _ = fderiv ℝ (z ∘ Coercivity.radial) (seedArgument minus θ).val (-((-1:ℝ) • e.val))
    rw [seedArgument_minus,neg_one_smul,neg_neg]

theorem H_turned (e f : planeAt θ) : AngularChain.H (fun q => z (seedArgument σ q)) θ e f =
    AngularChain.H z (seedArgument σ θ) (turnAngle σ θ e) (turnAngle σ θ f) := by
  have hn (a : planeAt θ) : ((-a : planeAt θ) : Space) = -a.val := rfl
  rcases signs σ with rfl | rfl
  · have h := H_antipode z θ (-e) (-f)
    rw [((angle_linear (fun q => z (-q)) θ).1 _).map_neg,
      ((angle_linear (fun q => z (-q)) θ).2.1 _).map_neg,neg_neg] at h
    rw [show (fun q => z (seedArgument plus q)) = fun q => z (-q) from
      funext fun q => congrArg z (seedArgument_plus q),h,AngularChain.H,AngularChain.H,
      turnPlane_val,turnPlane_val,hn,hn]
    change _ = fderiv ℝ (fderiv ℝ (z ∘ Coercivity.radial)) (seedArgument plus θ).val
      (-((1:ℝ) • e.val)) (-((1:ℝ) • f.val)) - fderiv ℝ (z ∘ Coercivity.radial)
        (seedArgument plus θ).val (Coercivity.symbol (seedArgument plus θ).val
          (-((1:ℝ) • e.val)) (-((1:ℝ) • f.val)))
    rw [seedArgument_plus,one_smul,one_smul]
  · rw [show (fun q => z (seedArgument minus q)) = z from
      funext fun q => congrArg z (seedArgument_minus q),AngularChain.H,AngularChain.H]
    change _ = fderiv ℝ (fderiv ℝ (z ∘ Coercivity.radial)) (seedArgument minus θ).val
      (-((-1:ℝ) • e.val)) (-((-1:ℝ) • f.val)) - fderiv ℝ (z ∘ Coercivity.radial)
        (seedArgument minus θ).val (Coercivity.symbol (seedArgument minus θ).val
          (-((-1:ℝ) • e.val)) (-((-1:ℝ) • f.val)))
    rw [seedArgument_minus,neg_one_smul,neg_one_smul,neg_neg,neg_neg]

end Angle

/-! ### The rows of norms -/

variable {R : Arrays} {p : Profiles} {K A η : ℝ}

private theorem incoming_le (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ l : ℝ≥0∞) :
    a₅ + a₆ + a₈ + a₉ ≤ l + (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉) :=
  (le_add_self (b := l + a₁ + a₂ + a₃ + a₄ + a₇)).trans_eq (by ring)

private theorem fields_le {l a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ f f' : ℝ≥0∞} (h : f ≤ f') :
    l + (f + a₂) ≤ l + f' + (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉) := by
  refine (add_le_add_right (add_le_add_left h a₂) l).trans ?_
  exact (le_self_add (b := a₁ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉)).trans_eq (by ring)

/-- The physical cap estimates bound the rows on every section and for every comparison constant
of its metric. -/
theorem expansion_rows {u : Seed} (h : Expansion R u p A η) {w : Sphere} {v : ℝ}
    (S : Section u w v) (P : Comparable K) (hP : ∀ y, P.matrix y = S.gamma R.g y) :
    FaceCapRows S R P p (ENNReal.ofReal (A*η)) := by
  obtain ⟨Q,hQ⟩ := h.plane w v S
  have hg : Q.g = P.g := funext fun y => by
    rw [← form_matrix P,← form_matrix Q,hP,hQ]
  refine FaceCapRows.same ?_ hg
  obtain ⟨h₁,h₂,h₃⟩ := h.norms w v S Q hQ
  refine ⟨(S.graph_coordinate hQ).symm.trans_le h₁,?_,fun e he => ?_,(incoming_le ..).trans h₂⟩
  · exact (fields_le le_self_add).trans h₂
  · refine le_trans ?_ (h₃ e he)
    exact add_le_add_left le_self_add _

/-- The rows at the angle of the seed are the rows of the signed phase. -/
theorem FaceCapRows.turn {u u₀ : Seed} {σ : Sign} {θ : Sphere} {c c₀ : ℝ}
    {S₀ : Section u₀ (seedArgument σ θ) c₀} {S : Section u θ c} {P : Comparable K} {B : ℝ≥0∞}
    (hX : S₀.X = S.X) (h : FaceCapRows S₀ R P p B) :
    FaceCapRows S (turnedArrays R σ) P p B := by
  have hb (F : Space → Chart.Form Space) : S.bilinear F = S₀.bilinear F := by
    unfold Section.bilinear
    rw [hX]
  have hc (F : Space → Space →L[ℝ] ℝ) : S.covector F = S₀.covector F := by
    unfold Section.covector
    rw [hX]
  have hs (F : Space → ℝ) : S.scalar F = S₀.scalar F := by
    unfold Section.scalar
    rw [hX]
  have hv (W : Space → Space) : S.covariant P R.g W = S₀.covariant P R.g W := by
    unfold Section.covariant Section.planar
    rw [hX]
  refine ⟨h.graph,le_of_eq_of_le ?_ h.fields,fun w hw => le_of_eq_of_le ?_
    (h.angular (turnAngle σ θ w) ((turnAngle_norm σ θ w).trans hw)),
    le_of_eq_of_le ?_ h.incoming⟩
  · rw [capFieldRow,capFieldRow]
    simp only [hb,hc,hs,hX]
    rfl
  · have h₁ (x : Space) : InitialCap.delta (turnedArrays R σ).chi θ x w =
        InitialCap.delta R.chi (seedArgument σ θ) x (turnAngle σ θ w) :=
      d_turned (fun q => R.chi q x) σ θ w
    have h₂ (x : Space) : InitialCap.delta (turnedArrays R σ).zeta θ x w =
        InitialCap.delta R.zeta (seedArgument σ θ) x (turnAngle σ θ w) :=
      d_turned (fun q => R.zeta q x) σ θ w
    have h₃ (x : Space) : InitialCap.delta (turnedArrays R σ).N θ x w =
        InitialCap.delta R.N (seedArgument σ θ) x (turnAngle σ θ w) :=
      d_turned (fun q => R.N q x) σ θ w
    rw [capAngularRow,capAngularRow]
    simp only [h₁,h₂,h₃]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ (hb _)) (congrArg _ (hc _)))
      (congrArg _ (hv _))
  · rw [capIncomingRow,capIncomingRow]
    simp only [hc,hs]
    rfl

end Curvature.Strategy.Provisional
