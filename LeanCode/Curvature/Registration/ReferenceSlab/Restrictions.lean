import Curvature.Registration.ReferenceSlab.Labels
import Curvature.Cartan.Represented.Coarea.Volume

/-!
# Restricting full face measures

For `st:global-maximal:reference` and `st:fd188-1:faces`, the
coarea formula uses the full original hypersurfaces. Every single
time has zero measure, on the whole slab and on each hypersurface.
Thus endpoint conventions agree for every cut, including singletons.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Angular (Sphere)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
variable {terminal : Bool} {R : UnitSlab terminal}

namespace UnitPhase

attribute [local instance] leafCountable

variable (P : UnitPhase R) (θ : Sphere)

theorem disintegration : Coarea.SheetDisintegration R.dV (P.μL θ) (P.b θ) :=
  (P.setting θ).volume_disintegration b₄

theorem face_time_null (v r : ℝ) :
    P.μL θ v {p | R.τ p.val = r} = 0 := (P.setting θ).nuL_section v r

theorem face_ends {I : Set ℝ} (hi : I.OrdConnected) (v : ℝ) :
    {p : P.face θ v | R.τ p.val ∈ I} =ᵐ[P.μL θ v]
      {p : P.face θ v | R.τ p.val ∈ interior I} := by
  let T := I \ interior I
  have hn : P.μL θ v (⋃ r ∈ T, {p | R.τ p.val = r}) = 0 :=
    (measure_biUnion_null_iff (Cartan.CutCoarea.finite_ends hi).countable).mpr
      fun r _ => P.face_time_null θ v r
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with p hp
  exact propext ⟨fun h => by_contra (fun he =>
    hp (mem_biUnion (show R.τ p.val ∈ T from ⟨h,he⟩) rfl)),fun h => interior_subset h⟩

theorem restrict {I : Set ℝ} (hi : MeasurableSet I) :
    Coarea.SheetDisintegration (R.dV.restrict (R.τ ⁻¹' I))
      (fun v => (P.μL θ v).restrict {p | R.τ p.val ∈ I}) (P.b θ) := by
  have h := P.disintegration θ
  have hm := hi.preimage R.slab.clock_smooth.continuous.measurable
  have he (f : R.M → ℝ≥0∞) (v : ℝ) :
      (∫⁻ p, ((R.τ ⁻¹' I).indicator f p.val) * ENNReal.ofReal (P.b θ p.val) ∂P.μL θ v) =
        ∫⁻ p in {p | R.τ p.val ∈ I}, f p.val * ENNReal.ofReal (P.b θ p.val) ∂P.μL θ v := by
    have hu : MeasurableSet {p : P.face θ v | R.τ p.val ∈ I} :=
      hm.preimage measurable_subtype_coe
    rw [← lintegral_indicator hu]
    refine lintegral_congr fun p => ?_
    by_cases hp : R.τ p.val ∈ I <;> simp [hp]
  refine ⟨h.measurable,h.nonneg,fun f hf => ?_,fun f hf => ?_⟩
  · exact (funext (he f)) ▸ h.sections _ (hf.indicator hm)
  · rw [← lintegral_indicator hm,h.disintegrate _ (hf.indicator hm)]
    exact lintegral_congr (he f)

include P θ in
theorem volume_ends {I : Set ℝ} (hi : I.OrdConnected) :
    R.dV.restrict (R.τ ⁻¹' I) = R.dV.restrict (R.τ ⁻¹' interior I) := by
  ext B hB
  have hf : Measurable (B.indicator (1 : R.M → ℝ≥0∞)) := measurable_const.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB,
    (P.restrict θ hi.measurableSet).disintegrate _ hf,
    (P.restrict θ isOpen_interior.measurableSet).disintegrate _ hf]
  refine lintegral_congr fun v => ?_
  rw [Measure.restrict_congr_set (P.face_ends θ hi v)]

end UnitPhase

namespace UnitSources

variable {n : ℕ} {ph : Fin n → UnitPhase R} (G : UnitSources ph) (γ : G.Γ)

theorem cut_ord : (G.cut γ).OrdConnected := by
  unfold cut UnitTime.cut
  apply R.J.connected.inter
  cases terminal <;> simp [UnitTime.sign,sub_nonneg]
  · exact ordConnected_Ici
  · exact ordConnected_Iic

theorem faceMeasure_closed (θ : Sphere) (v : ℝ) :
    G.faceMeasure γ θ v =
      ((G.phase γ).μL θ v).restrict {p | R.τ p.val ∈ G.cut γ} :=
  Measure.restrict_congr_set ((G.phase γ).face_ends θ (G.cut_ord γ) v).symm

end UnitSources
end Curvature.Registration
