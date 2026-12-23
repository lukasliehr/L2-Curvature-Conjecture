import Curvature.Optical.Bootstrap.Frame.Constant
import Curvature.Optical.InitialCap.Evolution

/-!
# The three input rows of the sharp cap

For the uses of Theorem `st:a16-optical-cap:traces` in the sharp prefixes. The section fields of the
physical arrays satisfy the metric and frame row, the row of the half norms with the coordinate
norm of `nd`, and the row of the two heat blocks, on the same graph and for every larger constant
of the metric comparison.
-/

open MeasureTheory Set Matrix
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)
open Bootstrap

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The physical fields along a section in its graph coordinates. -/
def Section.capFields {u : Seed} {w : Sphere} {v : ℝ} (S : Section u w v) (R : Arrays) :
    CapFields where
  χ := S.bilinear (R.chi w)
  kP := S.bilinear (R.kP w)
  kappa := S.covector (R.kappa w)
  kappaBar := S.covector (R.kappaBar w)
  zeta := S.covector (R.zeta w)
  defect y := R.d w (S.X y)
  db := S.covector (R.dlogb w)
  n y := R.n (S.X y)
  w := S.covector fun x => R.dP w x (R.tau w)
  mass y := R.M w (S.X y)

variable {R : Arrays} {u : Seed} {p : Profiles} {A η K₀ : ℝ}

theorem Expansion.rows (h : Expansion R u p A η) (hη : 0 ≤ η) (h₂ : 2 ≤ K₀) (hA : A ≤ K₀)
    {w : Sphere} {v : ℝ} (S : Section u w v) (P : Comparable K₀)
    (hP : ∀ y, P.matrix y = S.gamma R.g y) : CapFields.Bounds P (S.capFields R) p η := by
  obtain ⟨Q,hQ⟩ := h.plane w v S
  have he : P = Bootstrap.enlarge Q h₂ := plane_unique fun y => (hP y).trans (hQ y).symm
  subst he
  have hA' : ENNReal.ofReal (A * η) ≤ ENNReal.ofReal (K₀ * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA hη)
  obtain ⟨hg,hl,-⟩ := h.norms w v S Q hQ
  have hh {q : ℕ} (G : Bootstrap.Field q) :
      CapFields.half (Bootstrap.enlarge Q h₂) G ≤ fieldNorm Q G :=
    (Bootstrap.same_graph (Root.leaf (Bootstrap.enlarge Q h₂)) (Root.leaf Q) rfl rfl G
      (1/2)).trans_le le_self_add
  have hb {q : ℕ} (G : Bootstrap.Field q) :
      Bootstrap.Blocks.coordinate p (Root.leaf (Bootstrap.enlarge Q h₂)) G =
        heatBlocks p (Root.leaf Q) G :=
    same_heat p (Root.leaf (Bootstrap.enlarge Q h₂)) (Root.leaf Q) rfl rfl G
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (hg.trans hA')
    rw [S.graph_coordinate hQ]
    rfl
  · refine le_trans ?_ (hl.trans hA')
    have h₁ : fieldNorm Q (S.bilinear (R.chi w)) + fieldNorm Q (S.bilinear (R.kP w)) +
        fieldNorm Q (S.covector (R.kappa w)) + fieldNorm Q (S.covector (R.kappaBar w)) +
        fieldNorm Q (S.covector (R.zeta w)) + fieldNorm Q (S.scalar (R.d w)) +
        fieldNorm Q (S.covector (R.dlogb w)) ≤ S.listNorm R Q :=
      le_self_add.trans_eq (b := _ + fieldNorm Q (S.scalar (R.nu w)))
        (by rw [Section.listNorm]; abel)
    have h₂ : CutTrace.size (1/2) (fun y => R.n (S.X y) * R.d w (S.X y)) ≤
        S.massNorm R Q p := by
      rw [Section.massNorm]
      simp only [add_assoc]
      exact le_add_left le_self_add
    refine le_trans ?_ (add_le_add h₁ h₂)
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (hh _) (hh _)) (hh _)) (hh _)) (hh _)) (hh _)) (hh _)) le_rfl
  · refine le_trans ?_ (hl.trans hA')
    rw [CapFields.besov,hb,hb]
    refine le_add_left ?_
    rw [Section.massNorm]
    simp only [add_assoc]
    refine le_add_left (le_add_left (le_add_left (le_add_left ?_)))
    rw [← add_assoc]
    exact le_self_add

end Curvature.Optical.InitialCap
