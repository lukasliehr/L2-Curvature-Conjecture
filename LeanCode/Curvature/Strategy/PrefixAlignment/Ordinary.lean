import Curvature.Optical.Alignment.Data
import Curvature.Strategy.Provisional.Bootstrap.Transfer
import Curvature.Strategy.Provisional.Sharp

/-!
# The ordinary row of prefix alignment

For Lemma `st:fd152-4:alignment`. The hypotheses of `st:fd152-2:sharp` give a face of the sharp
prefix at every sign, angle and level without a smallness condition. Its parallel geometry agrees
with every planar setting in the graph labels, so the six energies of `χ, ζ, κ, κ̄, k_P, d` in the
planar setting are at most `2K_shη`. The two ray norms are part of the first row of the sharp
bounds.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Planar

open Sharp (slab)
open Sharp.Frame (SlabField components)

variable {K T : ℝ} {a b : ℕ}

theorem direction_field {Ω : TopologicalSpace.Opens Base} {w : Base} {Γ : Base → Mat}
    {F F' G : SlabField a b} (h : WeakDirection volume Ω w Γ F G) (he : ∀ z ∈ Ω, F z = F' z) :
    WeakDirection volume Ω w Γ F' G := fun i j =>
  have hm := ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet
  (h i j).congr (hm.mono fun z hz => by simp only [he z hz])
    (hm.mono fun z hz => by simp only [he z hz])

namespace Geometry
variable {A : Geometry K T} {F F' : SlabField a b}

theorem entries_field (h : EqOn F F' (strip T)) : A.entries F =ᵐ[slab T] A.entries F' := by
  rw [Sharp.slab_closed]
  exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun z hz =>
    congrArg (components (A.e z.1 z.2) a b) (h hz)

/-- The weak derivatives of a field only depend on its values on the closed cylinder. -/
def Bulk.congr (u : A.Bulk F) (h : EqOn F F' (strip T)) : A.Bulk F' where
  dt := u.dt
  dx := u.dx
  time_weak := direction_field u.time_weak fun _ hz => h (open_subset hz)
  space_weak k := direction_field (u.space_weak k) fun _ hz => h (open_subset hz)
  value_mem := u.value_mem.ae_eq (entries_field h)
  time_mem := u.time_mem
  space_mem := u.space_mem

/-- The planar energy only depends on the values of the field on the closed cylinder. -/
theorem energy_field (h : EqOn F F' (strip T)) : A.energy F = A.energy F' := by
  have hs : F =ᵐ[slab T] F' := by
    rw [Sharp.slab_closed]
    exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun z hz => h hz
  by_cases hu : Nonempty (A.Bulk F)
  · obtain ⟨u⟩ := hu
    have hv := u.value_congr (u.congr h) hs (left_mem_Icc.mpr A.time.1.le)
    rw [A.energy_of_bulk u,A.energy_of_bulk (u.congr h),Bulk.size,Bulk.size,Bulk.traceSize,
      Bulk.traceSize,Bulk.trace,Bulk.trace,hv,A.two_congr hs]
    rfl
  · rw [A.energy_outside hu,A.energy_outside fun ⟨u⟩ => hu ⟨u.congr h.symm⟩]

end Geometry
end Curvature.Optical.Planar

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Optical
open Optical.Alignment (FaceSetting faceE faceQ ordinaryRow)
open Optical.Bootstrap (scalarField)
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### The ray norms -/

section Rays
variable {S Λ D K : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
  {L : PrefixLabels h o} (H : L.Comparison D) {σ : Sign} {θ : Sphere} {c : ℝ}
  (Q : (L.graphChart σ θ).PlanarSetting c K) {k : ℕ}
include H

/-- The magnitude of a field in a planar setting is its length on the face. -/
theorem FaceChart.PlanarSetting.magnitude_eq (F : SlotField k) {z : ℝ × R₂}
    (hz : z ∈ ClosedData.cylinder 0 S R₂) :
    Q.A.magnitude ((L.graphChart σ θ).planeField c F) z =
      fieldLength T σ θ F ((L.graphChart σ θ).face c z) := by
  have he : Q.A.e z.1 z.2 = (L.setting H σ θ c).e z.1 z.2 :=
    Q.frame_eq H (L.setting H σ θ c).parallel (L.setting_initial H σ θ c) hz.1 z.2
  refine Eq.trans ?_ (((L.setting H σ θ c).list_length _ hz).symm.trans
    (L.length_setting H σ θ c F hz))
  exact congrArg (fun e => ‖Sharp.Frame.components e 0 k ((L.graphChart σ θ).planeField c F z)‖) he

theorem FaceChart.PlanarSetting.faceQ_le (F : SlotField k) :
    faceQ (FaceSetting.ofPlanar Q) F ≤ rayNorm T σ θ c S F := by
  change Sharp.Q S (Q.A.magnitude ((L.graphChart σ θ).planeField c F)) ≤ _
  rw [(L.graphChart σ θ).rayNorm_eq h c le_rfl F,Sharp.Q,Sharp.xt,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => ?_)
  rw [enorm_eq_self]
  refine Eq.trans_le (eLpNorm_congr_ae ?_) (le_iSup (fun y : R₂ => eLpNorm (fun t =>
    (T.phase σ).size (t,(L.graphChart σ θ).X (t,(c,y))) θ (F (t,(L.graphChart σ θ).X (t,(c,y)))))
      2 (volume.restrict (Icc 0 S))) y)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact Q.magnitude_eq H F (z := (t,y)) ⟨ht,mem_univ _⟩

end Rays

/-! ### The energies -/

namespace PrefixLabels.SharpInputs

variable {S Λ D d : ℝ} {G : Geometry S d} {h : UniformDatum G.transported Λ}
  {o : G.transported.slab.Oriented} {L : PrefixLabels h o} {p : Profiles}
  {C C_o C_ℓ a m η r K K' : ℝ} (I : L.SharpInputs p D C C_o C_ℓ a m η r) (hK : 1 ≤ K)
  (F : Sharp.Cutoff) (hη : 0 < η) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The face of the sharp prefix with sign σ, angle θ and level c. No smallness is used. -/
def selection : Bootstrap.Selection F p (sharpCost Λ D K C C_o C_ℓ) r η S :=
  .mk (I.sharpPrefix hK F) G.length hη σ θ c

variable (Q : (L.graphChart σ θ).PlanarSetting c K')

/-- The planar geometry of the selected face and the one of the planar setting agree. -/
theorem selection_agrees : (I.selection hK F hη σ θ c).planar.Agrees Q.A where
  metric t ht := by
    funext y
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h₁ := (I.selection hK F hη σ θ c).metric (t,y) ⟨ht,mem_univ _⟩
    refine (congrArg (fun B : R₂ →L[ℝ] R₂ →L[ℝ] ℝ => B v w) h₁).trans ?_
    exact (L.branch_metric I.comparison σ θ c (z := (t,y)) ⟨ht,mem_univ _⟩ v w).trans
      (Q.metric t ht y v w).symm
  frame t ht y := I.selection_frame hK σ θ c F hη Q ht y
  connection z hz := (Q.connection_eq I.comparison (z := z) hz).symm

/-- The energy of a field that is one of the fields of the selected face. -/
theorem selection_energy {k : ℕ} {U : SlabField 0 k} {f : SlotField k}
    (hU : Sharp.Frame.Smooth S U)
    (he : ∀ z ∈ ClosedData.cylinder 0 S R₂, U z = (L.graphChart σ θ).planeField c f z)
    (hb : (I.selection hK F hη σ θ c).B.FieldBound (I.selection hK F hη σ θ c).z η U) :
    faceE (FaceSetting.ofPlanar Q) f ≤ ENNReal.ofReal (2 * sharpCost Λ D K C C_o C_ℓ * η) := by
  refine le_trans (le_of_eq ?_) ((I.selection hK F hη σ θ c).energy_bound hU hb)
  exact (Planar.Geometry.energy_field he).symm.trans
    ((I.selection_agrees hK F hη σ θ c Q).energy_eq U).symm

include I hK F hη in
/-- The first row of the alignment data in a planar setting of the graph labels. -/
theorem ordinary_row {M : ℝ} (hM : 0 ≤ M)
    (hr : rayRow G.transported σ θ c S ≤ ENNReal.ofReal (M*η)) :
    ordinaryRow (FaceSetting.ofPlanar Q) ≤
      ENNReal.ofReal ((12 * sharpCost Λ D K C C_o C_ℓ + M) * η) := by
  let A := I.selection hK F hη σ θ c
  have hc := zero_lt_one.trans_le (I.cost_bounds hK).1
  have h₁ := I.selection_energy hK F hη σ θ c Q (f := chiField G.transported σ θ)
    (CutTrace.chi_smooth A.setting) (fun z hz => L.chi_eq I.comparison σ θ c hz)
      A.bounds.chi_fields
  have h₂ := I.selection_energy hK F hη σ θ c Q (f := zetaField G.transported σ θ)
    A.setting.zeta_smooth (fun z hz => L.zeta_eq I.comparison σ θ c hz) A.bounds.zeta_fields
  have h₃ := I.selection_energy hK F hη σ θ c Q (f := kappaField G.transported σ θ)
    (CutTrace.kappa_smooth A.setting) (fun z hz => L.kappa_eq I.comparison σ θ c hz)
      A.bounds.kappa_fields
  have h₄ := I.selection_energy hK F hη σ θ c Q (f := kappaBarField G.transported σ θ)
    A.setting.kappaBar_smooth (fun z hz => L.kappaBar_eq I.comparison σ θ c hz)
      A.bounds.kappaBar_fields
  have h₅ := I.selection_energy hK F hη σ θ c Q (f := secondField G.transported σ θ)
    (CutTrace.kP_smooth A.setting) (fun z hz => L.second_eq I.comparison σ θ c hz)
      A.bounds.kP_fields
  have h₆ := I.selection_energy hK F hη σ θ c Q (f := defectField G.transported σ θ)
    A.defect_smooth (fun z hz => L.defect_eq I.comparison σ θ c hz) A.bounds.defect_fields
  have h₇ : faceQ (FaceSetting.ofPlanar Q) (chiField G.transported σ θ) +
      faceQ (FaceSetting.ofPlanar Q) (defectField G.transported σ θ) ≤ ENNReal.ofReal (M*η) :=
    (add_le_add (Q.faceQ_le I.comparison _) (Q.faceQ_le I.comparison _)).trans
      ((le_self_add.trans le_self_add).trans hr)
  have hs : 0 ≤ 2 * sharpCost Λ D K C C_o C_ℓ * η := by positivity
  have hm : 0 ≤ M * η := mul_nonneg hM hη.le
  rw [ordinaryRow,add_assoc (_ + _)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅)
    h₆) h₇).trans_eq ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end PrefixLabels.SharpInputs
end Curvature.Strategy.Provisional
