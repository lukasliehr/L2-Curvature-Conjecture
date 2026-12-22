import Curvature.Dispersive.Phase.Slab
import Curvature.Optical.NormalizedPhase.Manifold.Metric

/-!
# The time slab of a normal product

For Lemma `st:fd119-1:slab`. The inclusion takes the gradient of the restriction of a
function on the slab to its gradient for `-n²dt² + g`. Hence the clock has gradient `-n⁻¹T`,
lapse n and unit normal T. The boundary consists of the included endpoint slices, and the
slices are embedded copies of ℝ³.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase.Product

open Angular (Space)
open NormalData (Event)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I)

/-- The clock of the product. -/
def clock (q : P.domain × Space) : ℝ := q.1.val

theorem smooth_time : Slab.Smooth I (Prod.fst : Event → ℝ) := fun _ _ =>
  ⟨univ,Prod.fst,isOpen_univ,mem_univ _,contDiff_fst.contDiffOn,EventuallyEq.rfl⟩

theorem smooth_clock : SmoothScalar A P.clock := smooth_scalar (J := P.domain) smooth_time

variable {P} {q : P.domain × Space} {F : Event → ℝ}

theorem restrict_deriv (hF : DifferentiableWithinAt ℝ F P.slab (incl q)) (v : TangentSpace A q) :
    mvfderiv A (F ∘ incl) q v = fderivWithin ℝ F P.slab (incl q) (dι q v) :=
  DFunLike.congr_fun (has_deriv hF).mfderiv v

/-- The gradient of a restriction, in the coordinates of the slab. -/
theorem restrict_gradient (hF : DifferentiableWithinAt ℝ F P.slab (incl q)) {Z : Event}
    (hZ : ∀ X, P.metric (incl q) Z X = fderivWithin ℝ F P.slab (incl q) X) :
    dι q (gradient A P.field (F ∘ incl) q) = Z := by
  apply (P.metric_invertible (incl_mem q)).injective
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨v,rfl⟩ := (incl_invertible q).surjective X
  rw [hZ,← restrict_deriv hF]
  exact P.lorentzian.toSmoothMetric.gradient_pairing _ _ _

theorem clock_deriv (v : TangentSpace A q) : mvfderiv A P.clock q v = (dι q v).1 := by
  have h := restrict_deriv (P := P) (q := q) (F := Prod.fst) differentiableWithinAt_fst v
  rw [fderivWithin_fst (P.unique _ (incl_mem q))] at h
  exact h

theorem clock_gradient (q : P.domain × Space) :
    dι q (gradient A P.field P.clock q) = -(P.n (incl q))⁻¹ • P.T (incl q) := by
  refine restrict_gradient (F := Prod.fst) differentiableWithinAt_fst fun X => ?_
  have hn := (P.n_pos (incl_mem q)).ne'
  rw [map_smul,smul_apply,smul_eq_mul,P.T_pair (incl_mem q),
    fderivWithin_fst (P.unique _ (incl_mem q))]
  change _ = X.1
  field_simp

theorem clock_square (q : P.domain × Space) :
    clockSquare A P.field P.clock q = -((P.n (incl q))⁻¹)^2 := by
  rw [clockSquare,field_apply,clock_gradient,map_smul,map_smul,smul_apply,P.T_unit (incl_mem q)]
  simp only [smul_eq_mul]
  ring

/-- The lapse of the clock is n. -/
theorem lapse_eq (q : P.domain × Space) :
    Curvature.lapse A P.field P.clock q = P.n (incl q) := by
  rw [Curvature.lapse,clock_square,neg_neg,
    Real.sqrt_sq (inv_pos.mpr (P.n_pos (incl_mem q))).le,inv_inv]

/-- The unit normal of the clock is `n⁻¹∂_t`. -/
theorem normal_eq (q : P.domain × Space) :
    dι q (normal A P.field P.clock q) = P.T (incl q) := by
  have hn := (P.n_pos (incl_mem q)).ne'
  rw [normal,map_smul,clock_gradient,lapse_eq,smul_smul,neg_mul_neg,mul_inv_cancel₀ hn,one_smul]

theorem interior_iff (q : P.domain × Space) :
    (A).IsInteriorPoint q ↔ P.clock q ∈ interior P.domain.carrier := by
  have hb := (P.domain.interval_product (E := Space) (M := Space)).2.2.2
  have hq : (A).IsBoundaryPoint q ↔ q.1.val ∈ P.domain.ends := by
    change q ∈ (A).boundary (P.domain × Space) ↔ _
    rw [hb]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,hq,P.domain.ends_iff,
    ← P.domain.mem_lowerEnd_iff,← P.domain.mem_upperEnd_iff,not_or]
  exact (P.domain.interior_iff q.1).symm

variable (P)

/-- The product is a temporal slab with slices `{r} × ℝ³`. -/
theorem temporal : Coarea.TemporalSlab (V := Space) A P.field P.domain P.clock
    (fun _ => Space) slice where
  dimension := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  spatial := finrank_euclideanSpace_fin
  metric := P.lorentzian
  clock := (Coarea.scalar_contMDiff P.smooth_clock).of_le (by simp)
  timelike q := by
    rw [clock_square]
    exact neg_neg_of_pos (pow_pos (inv_pos.mpr (P.n_pos (incl_mem q))) 2)
  values q := q.1.property
  interior := interior_iff
  levels r := by
    ext q
    refine ⟨?_,fun h => ⟨q.2,Prod.ext (Subtype.ext (Eq.symm h)) rfl⟩⟩
    rintro ⟨x,rfl⟩
    rfl
  embedding := slice_embedding
  smooth := slice_smooth
  immersion r x := by
    intro v w h
    have hv := (Interval.slice_deriv r x v).symm.trans
      ((congrArg (dι (slice r x)) h).trans (Interval.slice_deriv r x w))
    exact congrArg Prod.snd hv

/-- The time orientation in which `∂_t` is future directed. -/
def orientation : DivCurl.TimeOrientation A P.field := P.temporal.orientation

variable {P} in
theorem future_iff (v : TangentSpace A q) :
    P.orientation.future q v ↔ P.metric (incl q) (dι q v) (dι q v) < 0 ∧ 0 < (dι q v).1 := by
  rw [← clock_deriv]
  exact P.temporal.future_iff_dt_pos q v

/-- The product is a time slab, condition (S1) of `st:dispersive:setting`. -/
theorem timeSlab : Dispersive.TimeSlab (V := Space) A P.field P.domain P.clock
    (fun _ => Space) slice P.orientation where
  toTemporalSlab := P.temporal
  atlas := transitions
  smooth_clock := P.smooth_clock
  onto := by
    ext s
    exact ⟨fun ⟨q,h⟩ => h ▸ q.1.property,fun h => ⟨(⟨s,h⟩,0),rfl⟩⟩
  past := P.temporal.negative_gradient_future

end Curvature.Optical.NormalizedPhase.Product
