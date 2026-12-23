import Curvature.Aggregation.PrefixHeat.Signed
import Curvature.Strategy.Provisional.CapBounds

/-!
# Initial half norms on the sections of a signed prefix

For Lemma `st:fd147-3:cut-heat`, step 2. In the section charts the initial section `{u_- = v}` is
the cap of the face of `v_-` at level `-v`, with the same metric. The classical initial values of
`χ, ζ, k_P, k₁, d` are the fields of this cap. So their half norms, for the closed connection
gradient of the section metric, are terms of the row of fields in the cap bounds.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Bootstrap.CapFields (half)
open Optical.FixedFace (form_ext form_scalar form_covector form_bilinear)
open Optical.InitialCap (fieldNorm)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {S Λ K : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} (L : LabelCharts h)
    (θ : Sphere) (H : (L.graphChart minus θ).Comparison K) (v : ℝ)

/-- The initial section of the ray chart is the cap at the level `-v`, with the same tangents. -/
theorem minusRay_cap (y w : TransportCap.Plane) :
    (minusRay L θ H).x 0 (v,y) = (L.capSection minus θ (-v)).X y ∧
      (minusRay L θ H).tangent 0 (v,y) w = fderiv ℝ (L.capSection minus θ (-v)).X y w := by
  refine ⟨(L.capSection_X minus θ (-v) y).symm,?_⟩
  rw [L.capSection_tangent minus θ (-v) y w]
  refine (flipped_deriv L θ 0 (v,y) (0,w)).trans ?_
  rw [levelFlip_apply,levelFlip_apply,neg_zero]

/-- The five coefficients on the cap at the level `-v` of `v_-`. -/
def capField : (F : CutField) → Bootstrap.Field F.rank
  | .chi => (L.capSection minus θ (-v)).bilinear ((capArrays T minus).chi θ)
  | .zeta => (L.capSection minus θ (-v)).covector ((capArrays T minus).zeta θ)
  | .kP => (L.capSection minus θ (-v)).bilinear ((capArrays T minus).kP θ)
  | .k₁ => (L.capSection minus θ (-v)).covector ((capArrays T minus).kappa θ)
  | .d => (L.capSection minus θ (-v)).scalar ((capArrays T minus).d θ)

/-- The classical initial values of the coefficients are the fields of the cap. -/
theorem sectionTensor_cap (F : CutField) :
    sectionTensor (minusRay L θ H).toSliceChart 0 v (F.tensor (T.phase minus) θ) =
      capField L θ v F := by
  have hx (y : TransportCap.Plane) := (minusRay_cap L θ H v y y).1
  have ht (y w : TransportCap.Plane) := (minusRay_cap L θ H v y w).2
  funext y
  refine form_ext fun w => ?_
  refine (sectionTensor_apply (minusRay L θ H).toSliceChart 0 v (F.tensor (T.phase minus) θ)
    y w).trans ?_
  simp only [hx y,ht y]
  set R := capArrays T minus with hR
  set s := L.capSection minus θ (-v) with hs
  cases F
  · exact (form_bilinear (fun z => InitialCap.pull (R.chi θ (s.X z.2)) (fderiv ℝ s.X z.2))
      (z := ((0:ℝ),y)) w).symm
  · exact (form_covector (fun z => (R.zeta θ (s.X z.2)).comp (fderiv ℝ s.X z.2))
      (z := ((0:ℝ),y)) w).symm
  · exact (form_bilinear (fun z => InitialCap.pull (R.kP θ (s.X z.2)) (fderiv ℝ s.X z.2))
      (z := ((0:ℝ),y)) w).symm
  · exact (form_covector (fun z => (R.kappa θ (s.X z.2)).comp (fderiv ℝ s.X z.2))
      (z := ((0:ℝ),y)) w).symm
  · exact (form_scalar (fun z => R.d θ (s.X z.2)) (z := ((0:ℝ),y)) w).symm

/-- The metric of the initial section is the metric of the graph labels at the level `-v`. -/
theorem minusRay_matrix (hK : 1 ≤ K) (y : TransportCap.Plane) :
    (sectionPlane (minusRay L θ H).toSliceChart hK (zero_time T) v).matrix y =
      (L.graphChart minus θ).sectionMatrix (0,(-v,y)) := by
  have hb (i : Fin 2) : EuclideanSpace.basisFun (Fin 2) ℝ i = Sobolev.axis i :=
    EuclideanSpace.basisFun_apply ..
  have ht (w : TransportCap.Plane) : (minusRay L θ H).tangent 0 (v,y) w =
      Parabolic.spatialDeriv (L.graphChart minus θ).X (0,(-v,y)) (0,w) := by
    refine (flipped_deriv L θ 0 (v,y) (0,w)).trans ?_
    rw [levelFlip_apply,levelFlip_apply,neg_zero]
  refine Matrix.ext fun i j => ?_
  change T.slab.slice (0,_) ((minusRay L θ H).tangent 0 (v,y) (Sobolev.axis i))
    ((minusRay L θ H).tangent 0 (v,y) (Sobolev.axis j)) =
      (L.graphChart minus θ).metric (0,(-v,y)) (0,EuclideanSpace.basisFun (Fin 2) ℝ i)
        (0,EuclideanSpace.basisFun (Fin 2) ℝ j)
  rw [ht,ht,hb,hb]
  rfl

/-- The half norms of the five coefficients are at most the row of fields of the cap bounds. -/
theorem capField_half {p : Heat.Profiles} {a C : ℝ} (B : CapBounds L p a C) (hK : 1 ≤ K)
    (F : CutField) : sectionHalf (minusRay L θ H).toSliceChart hK (zero_time T) v
      (F.tensor (T.phase minus) θ) ≤ ENNReal.ofReal (C*a) := by
  set P := sectionPlane (minusRay L θ H).toSliceChart hK (zero_time T) v with hP
  have h₁ := (B.rows minus θ (-v) P (minusRay_matrix L θ H v hK)).fields
  have h₂ : sectionHalf (minusRay L θ H).toSliceChart hK (zero_time T) v
      (F.tensor (T.phase minus) θ) = half P (capField L θ v F) := by
    rw [sectionHalf,sectionTensor_cap]
    rfl
  have hh {q : ℕ} (G : Bootstrap.Field q) : half P G ≤ fieldNorm P G := le_self_add
  rw [h₂]
  refine le_trans ?_ h₁
  rw [capFieldRow]
  refine le_trans ?_ (le_self_add.trans le_self_add)
  cases F
  · exact (hh _).trans ((((le_self_add.trans le_self_add).trans le_self_add).trans
      le_self_add).trans le_self_add)
  · exact (hh _).trans ((le_add_self.trans le_self_add).trans le_self_add)
  · exact (hh _).trans ((((le_add_self.trans le_self_add).trans le_self_add).trans
      le_self_add).trans le_self_add)
  · exact (hh _).trans (((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add)
  · exact (hh _).trans (le_add_self.trans le_self_add)

end Curvature.Aggregation.PrefixHeat

namespace Curvature.Aggregation.PrefixData.Base

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε) {Λ K : ℝ}
    {h : UniformDatum X.T Λ} (L : LabelCharts h)

/-- The five initial half norms of the signed prefix, for both branches. -/
theorem signed_capHalf (hK : 2 ≤ K) (H : ∀ θ, (L.graphChart minus θ).Comparison K)
    (hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64))
    (hb : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, |X.defect q θ| ≤ 1/64/2)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign) {q : Heat.Profiles} {a Cc : ℝ}
    (B : Strategy.Provisional.CapBounds L q a Cc) (F : CutField) (v : ℝ) (θ : Sphere) :
    (X.signedPrefix L hK H hη hb s σ).capHalf v θ
      (F.tensor (X.signedPrefix L hK H hη hb s σ).phase θ) ≤ ENNReal.ofReal (Cc*a) := by
  refine le_trans (le_of_eq ?_)
    (PrefixHeat.capField_half L θ (H θ) v B (one_le_two.trans hK) F)
  have hj (x : Space) : F.tensor (increasing X.T σ) θ (0,x) = F.tensor X.phase θ (0,x) := by
    have hq := (X.branch_fields σ (q := (0,x)) ⟨le_rfl,X.T.pos.le⟩ θ).2.2.2.2
    cases F <;> simp only [CutField.tensor,hq]
  refine congrArg (Optical.Planar.fractional _ (1/2)) (funext fun y => ?_)
  refine congrArg (Tensor.covariantEquiv Sharp.X F.rank).symm ?_
  exact congrArg (fun U : (ℝ × Space) [×F.rank]→L[ℝ] ℝ => (U.compContinuousLinearMap fun _ =>
    (ContinuousLinearMap.inr ℝ ℝ Space).comp ((PrefixHeat.minusRay L θ (H θ)).tangent 0
      (v,y))).toMultilinearMap) (hj _)

end Curvature.Aggregation.PrefixData.Base
