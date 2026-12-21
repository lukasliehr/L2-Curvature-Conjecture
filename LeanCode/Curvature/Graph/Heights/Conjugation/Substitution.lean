import Curvature.Graph.Heights.Basic
import Curvature.Connection.Buffer.OpenDomain
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.Holder

/-!
# Smooth substitution on the closed label ball

Step 2 of `st:fd030-3:heights`. Radial retraction preserves the
exact range of a continuous field on the closed ball. The order-zero
bounded substitution theorem therefore applies on the original open
coefficient domain. Restriction then gives the spatial L⁴ classes.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

open Connection.Buffer (Cb)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def retract (x : X) : P.K :=
  ⟨P.x₀ + (P.r / max P.r ‖x-P.x₀‖) • (x-P.x₀),by
    have hr := P.pos
    have h := hr.trans_le (le_max_left P.r ‖x-P.x₀‖)
    rw [Ball.K,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le h.le)]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hr.le h.le)).trans_eq
      (div_mul_cancel₀ _ h.ne')⟩

theorem retract_continuous : Continuous (retract P) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.add
    ((continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      (fun x => (P.pos.trans_le (le_max_left _ ‖x-P.x₀‖)).ne')).smul
        (continuous_id.sub continuous_const))

theorem retract_fixed (x : P.K) : retract P x.val = x := by
  have hx : ‖x.val-P.x₀‖ ≤ P.r := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp x.property
  apply Subtype.ext
  change P.x₀ + (P.r / max P.r ‖x.val-P.x₀‖) • (x.val-P.x₀) = x.val
  rw [max_eq_left hx,div_self P.pos.ne',one_smul,add_sub_cancel]

def extension : C(P.K,V) →L[ℝ] (X →ᵇ V) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => f (retract P x)) (f.continuous.comp (retract_continuous P))
        ‖f‖ (fun _ => f.norm_coe_le_norm _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
        fun _ => f.norm_coe_le_norm _

def lift : C(P.K,V) →L[ℝ] Cb 0 V :=
  (Connection.Buffer.join (r := 0) fun _ => extension P).codRestrict (Cb 0 V)
    (fun _ _ h => False.elim (Nat.not_lt_zero _ h))

theorem lift_apply (f : C(P.K,V)) (x : X) : Cb.field (lift P f) x = f (retract P x) := rfl

theorem lift_range (f : C(P.K,V)) :
    closure (range (Cb.field (lift P f))) = range f := by
  have he : range (Cb.field (lift P f)) = range f := by
    apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,(lift_apply P f x).symm⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨x.val,by rw [lift_apply,retract_fixed]⟩
  rw [he,(isCompact_range f.continuous).isClosed.closure_eq]

def valid (D : Set V) : Set C(P.K,V) := {f | ∀ x, f x ∈ D}

theorem valid_eq (D : Set V) : valid P D = lift P ⁻¹' Cb.domain 0 D := by
  ext f
  change (∀ x, f x ∈ D) ↔ closure (range (Cb.field (lift P f))) ⊆ D
  rw [lift_range,range_subset_iff]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {D : Set V} {F : V → W}

theorem valid_open (hD : IsOpen D) : IsOpen (valid P D) := by
  rw [valid_eq]
  exact (Cb.domain_open 0 hD).preimage (lift P).continuous

def substitute (F : V → W) (f : C(P.K,V)) : X →ᵇ W :=
  Cb.read (Connection.Buffer.zero 0) (Cb.substitute F (lift P f))

theorem substitute_apply (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D)
    {f : C(P.K,V)} (hf : f ∈ valid P D) (x : X) :
    substitute P F f x = F (f (retract P x)) := by
  have he : lift P f ∈ Cb.domain 0 D := (valid_eq P D).le hf
  exact congrFun (Cb.substitute_field hD hF he) x

theorem substitute_smooth (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) :
    ContDiffOn ℝ ∞ (substitute P F) (valid P D) :=
  (Cb.read (Connection.Buffer.zero 0)).contDiff.comp_contDiffOn
    ((Cb.substitute_smooth 0 hD hF).comp (lift P).contDiff.contDiffOn
      fun _ hf => (valid_eq P D).le hf)

def inject (q : ℝ≥0∞) [Fact (1 ≤ q)] : (X →ᵇ V) →L[ℝ] Lp V q P.μ :=
  BoundedContinuousFunction.toLp q P.μ ℝ

theorem inject_ae (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : X →ᵇ V) :
    (inject P q f : X → V) =ᵐ[P.μ] f :=
  BoundedContinuousFunction.coeFn_toLp q P.μ ℝ f

def applyLp : (X →ᵇ (V →L[ℝ] W)) →L[ℝ] Lp V 4 P.μ →L[ℝ] Lp W 4 P.μ :=
  ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL P.μ ⊤ 4 4).comp (inject P ⊤)

theorem applyLp_ae (f : X →ᵇ (V →L[ℝ] W)) (g : Lp V 4 P.μ) :
    (applyLp P f g : X → W) =ᵐ[P.μ] fun x => f x (g x) := by
  refine ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder
    (r := 4) (inject P ⊤ f) g).trans ?_
  filter_upwards [inject_ae P ⊤ f] with x hx
  rw [hx]
  rfl

end Curvature.Graph.Heights.Conjugation
