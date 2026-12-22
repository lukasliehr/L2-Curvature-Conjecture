import Curvature.Initial.CutoffData.Basic
import Curvature.Initial.SpatialImprovement
import Curvature.Initial.Strip

/-!
# The fixed preparation and selected strip inputs

Definition `st:fm069-2:strip`. The annular tuple and the cutoff
threshold are those of one set of parameters. A selected input
has only its size bound and direction. The graph and the estimates
are consequences of the earlier spatial theorem.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedStrip
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

structure Preparation (p : Parameters A) where
  dyadic : Dyadic
  Cdata : ℝ
  T : ℕ → ℝ
  one : 1 ≤ Cdata
  positive : ∀ j, 2 ≤ j → 0 < T j
  normalized : ∀ D : CutoffInput p, Annulus.Defects.Conclusion D Cdata T
  Cp : ℝ
  D₀ : ℝ
  CL : ℝ
  CG : ℝ
  εL : ℝ
  dominates : √2 * Cdata ≤ Cp
  witness : Improvement.Witness p Cp D₀ CL CG εL

theorem of_cutoff (a : CutoffData.Choices p) :
    ∃ P : Preparation p, P.dyadic = a.dyadic ∧ P.Cp = max a.C₀ (√2 * P.Cdata) := by
  obtain ⟨Cdata,T,hC,hT,hd⟩ := Annulus.normalized_data p
  let Cp := max a.C₀ (√2 * Cdata)
  obtain ⟨D₀,CL,CG,εL,h⟩ := SpatialImprovement.improve p Cp (a.constant.trans (le_max_left ..))
  exact ⟨⟨a.dyadic,Cdata,T,hC,hT,hd,Cp,D₀,CL,CG,εL,le_max_right ..,h⟩,rfl,rfl⟩

namespace Preparation
variable (P : Preparation p)

def threshold := Strip.threshold P.Cp P.εL

theorem threshold_pos : 0 < P.threshold := Strip.threshold_pos P.witness

theorem threshold_eq : P.threshold =
    min P.εL (min 1 (Parabolic.Continuation.Threshold.ε / (3*P.Cp))) := rfl

theorem bounds {e : ℝ} (hs : e ≤ P.threshold) :
    e ≤ P.εL ∧ e ≤ 1 ∧ 3 * P.Cp * e ≤ Parabolic.Continuation.Threshold.ε ∧
    P.CG * e ≤ Parabolic.Continuation.Threshold.ε / 2 ∧ P.CG * e ≤ 1/4 ∧ P.CL * e ≤ 1/8 :=
  Strip.threshold_bounds P.witness hs

theorem prepared (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (hp : 0 < D.d.η.toReal) : Prepared P.Cp D.d.η.toReal D.g D.k :=
  Strip.prepared (P.normalized D) P.one P.dominates hp (P.bounds hs).2.1 (P.bounds hs).2.2.1

theorem angular : ∃ CS : ℝ, 1 ≤ CS ∧ ∀ D : CutoffInput p, D.d.η.toReal ≤ P.threshold →
    0 < D.d.η.toReal → ForcedStrip.S1 CS D.d.η.toReal D.g D.k := by
  obtain ⟨CS,hC,h⟩ := Annulus.normalized_preparation p P.one
  refine ⟨CS,hC,fun D hs hp => (h D hp (le_min (P.bounds hs).2.1 ?_)
    (P.normalized D).preparation).2.1⟩
  have hc := zero_lt_one.trans_le P.one
  rw [le_div_iff₀' (by positivity)]
  have he := mul_le_mul_of_nonneg_right P.dominates hp.le
  linarith only [he,(P.bounds hs).2.2.1]

/-- All orthogonal frames use one common construction. -/
def uniform (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) :
    Strip.Uniform D.d.η.toReal P.D₀ P.CL P.CG D.g D.k :=
  (Strip.uniform P.witness D hs (P.normalized D) P.one P.dominates).some

theorem conclusions (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) :
    Strip.Conclusions (P.uniform D hs) := Strip.Uniform.conclusions _

theorem trial (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (hp : 0 < D.d.η.toReal)
    (U : Strip.Uniform D.d.η.toReal P.D₀ P.CL P.CG D.g D.k) (Q : Matrix3) (hQ : Qᵀ*Q = 1) :
    TrialPrefix P.Cp D.d.η.toReal D.g D.k Q (U.member Q hQ).graph 2 P.D₀ := by
  have hb : (2:ℝ) ∈ Icc (-1:ℝ) 2 := right_mem_Icc.mpr (by norm_num)
  have ht := (U.member Q hQ).boot hp 2 hb
  refine TrialPrefix.of_boot ⟨P.prepared D hs hp,Strip.Charts.axes hQ,hb,
    (U.member Q hQ).later,(U.member Q hQ).collar,?_,?_⟩ P.witness.bootstrap ht
  · intro z hz
    exact ht.slope z hz
  · intro z hz
    exact ht.lapse z hz

end Preparation

/-- The selected datum has no graph or estimates among its fields. -/
structure Datum (P : Preparation p) where
  input : CutoffInput p
  small : input.d.η.toReal ≤ P.threshold
  w : Sphere

namespace Datum
variable {P : Preparation p} (D : Datum P)

abbrev ε := D.input.d.η.toReal
abbrev g := D.input.g
abbrev k := D.input.k

theorem size : D.ε ∈ Icc 0 P.threshold := ⟨ENNReal.toReal_nonneg,D.small⟩

theorem cutoff : D.ε ≤ p.η₁ := D.input.small_real

theorem pair (x : Ambient) :
    D.g x = p.cut.metric D.input.g₀ ((4:ℝ) • x) ∧
    D.k x = (4:ℝ) • p.cut.second D.input.g₀ D.input.k₀ ((4:ℝ) • x) :=
  D.input.normalized x

abbrev uniform := P.uniform D.input D.small

theorem chart :
    ∃ i, D.w ∈ Local.RotationCover.small.U i ∧
      let Q := Local.RotationCover.small.Q i D.w.val
      Qᵀ * Q = 1 ∧ euclideanOperator Q (axis 2) = D.w.val := by
  obtain ⟨i,hi⟩ := Local.RotationCover.small.cover D.w
  exact ⟨i,hi,(Local.RotationCover.small.valid i _ hi).1,
    (Local.RotationCover.small.valid i _ hi).2.2⟩

end Datum
end Curvature.Initial.SelectedStrip
