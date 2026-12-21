import Curvature.Bel.Restrictions
import Curvature.Bel.Cuts.Data
import Curvature.Bel.Cuts.Divergence
import Curvature.Bel.Region.Current

/-!
# Open data for comparison cuts and currents

Definition 19.41 (`st:fd021-1:open-data`). The smooth representative
of the weighted current is specified on an open neighbourhood of the
whole compact region. Its value and divergence identities are required
only on the closed cut. The intersection-null condition belongs to the
existence result and is separate from the definition.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

structure OpenData {R : Region} (c : Restrictions R)
    (P : ChartPoint → ChartPoint →L[ℝ] ℝ) where
  data : Cuts.Data c.Index
  contains : R.omega ⊆ data.U
  selected : data.S = c.selected
  cut : data.D = c.D
  agrees : ∀ i, EqOn (data.f i) (c.f i) (data.U ∩ R.O)
  V : ChartPoint → ChartPoint
  smooth : ContDiffOn ℝ ∞ V data.U
  weighted : ∀ p ∈ c.D, V p = R.density p • R.current P p
  divergence : ∀ p ∈ c.D, Cuts.divergence V p = R.density p * R.Divergence (R.current P) p

namespace OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) {p : ChartPoint}

def NullOverlaps : Prop :=
  ∀ i ∈ A.data.S, ∀ j ∈ A.data.S, i ≠ j → A.data.σ i (A.data.face i ∩ A.data.face j) = 0

theorem mem_face (i : c.Index) :
    p ∈ A.data.face i ↔ p ∈ c.D ∧ c.f i p = 0 := by
  rw [Cuts.Data.face, A.cut, mem_inter_iff]
  refine and_congr_right fun h => ?_
  have hu := A.contains (c.subset h)
  exact (and_iff_right hu).trans (by rw [A.agrees i ⟨hu,c.subset_O h⟩])

theorem face_graph : A.data.face c.graph = c.D ∩ R.initial := by
  ext p
  rw [A.mem_face, mem_inter_iff]
  refine and_congr_right fun h => ?_
  exact sub_eq_zero.trans (and_iff_right (c.subset h)).symm

theorem face_top : A.data.face c.top = c.D ∩ R.leaf c.ell := by
  ext p
  rw [A.mem_face, mem_inter_iff]
  refine and_congr_right fun h => ?_
  exact (sub_eq_zero.trans eq_comm).trans (and_iff_right (c.subset_O h)).symm

theorem face_side : A.data.face c.side = c.D ∩ R.side := by
  ext p
  rw [A.mem_face, mem_inter_iff]
  exact and_congr_right fun h => (and_iff_right (c.subset h)).symm

theorem face_light (o : c.Opt) :
    A.data.face (c.light o) = c.D ∩ o.val.1.level o.val.2 := by
  ext p
  rw [A.mem_face, mem_inter_iff]
  refine and_congr_right fun h => ?_
  exact sub_eq_zero.trans (and_iff_right (c.subset_O h)).symm

theorem face_bottom (s : c.Low) :
    A.data.face (c.bottom s) = c.D ∩ R.leaf s.val := by
  ext p
  rw [A.mem_face, mem_inter_iff]
  refine and_congr_right fun h => ?_
  exact sub_eq_zero.trans (and_iff_right (c.subset_O h)).symm

theorem face_subset {i : c.Index} (hp : p ∈ A.data.face i) : p ∈ c.D :=
  (A.mem_face i).mp hp |>.1

theorem face_O {i : c.Index} (hp : p ∈ A.data.face i) : p ∈ R.O :=
  c.subset_O (A.face_subset hp)

/-- The derivative agrees on the entire overlap where the defining
function is smooth, even when the point belongs to the top face. -/
theorem derivative (i : c.Index) (hp : p ∈ R.O) (hw : p ∈ A.data.W i) :
    fderiv ℝ (A.data.f i) p = fderivWithin ℝ (c.f i) R.O p :=
  (ChartSmooth.derivative_eq R.unique (A.data.openW i) (A.data.smooth i)
    (fun _ hx => A.agrees i ⟨A.data.sub i hx.2,hx.1⟩) hp hw).symm

theorem face_derivative {i : c.Index} (hp : p ∈ A.data.face i) :
    fderiv ℝ (A.data.f i) p = fderivWithin ℝ (c.f i) R.O p :=
  A.derivative i (A.face_O hp) (A.data.Z_sub i hp.2)

theorem action {i : c.Index} (hp : p ∈ A.data.face i) :
    A.data.action i A.V p =
      R.density p * fderivWithin ℝ (c.f i) R.O p (R.current P p) := by
  rw [Cuts.Data.action,A.face_derivative hp,A.weighted p (A.face_subset hp), map_smul, smul_eq_mul]

end OpenData
end Curvature.Bel
