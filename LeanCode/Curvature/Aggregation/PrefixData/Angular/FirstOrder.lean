import Curvature.Aggregation.AngularProducts.Slab
import Curvature.Aggregation.CapInputs.Fields
import Curvature.Aggregation.PrefixData.Angular.Records
import Curvature.Aggregation.PrefixData.Angular.Rows
import Curvature.Aggregation.PrefixHeat.SignedTransfer

/-!
# Row (1) of the transport data on the signed prefixes

For `st:fd147-3:rays`. A signed prefix formed from the product has the fields of `u_-` on the closed
slab, and the curves of its transported charts are the rays of the faces of `u_-`. So the first
bounds of the transport data follow, on every cap of the aperture `c_*` and at every centre, from
the bounds of the prefix and the angular increments of the records. The centre norm uses the bound
on every ray and no exceptional set.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Chart (Form)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (OrdinaryLength ordinaryLength)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional
open TransportCap (Plane)

/-- A form which vanishes on T in both slots has the observer length of its spatial slots. -/
theorem spatial_observer {J : Time.Domain} {D : NormalSlab J Space Space} {q : Event}
    (hq : q.1 ∈ J.carrier) {F : Form Event} (h₁ : F (D.T q) = 0) (h₂ : ∀ Y, F Y (D.T q) = 0) :
    TransportCap.tensorLength D q (TransportCap.spatial F) = PhaseSlab.size D q (two F) := by
  rw [Canonical.length_spatial hq]
  refine (Canonical.size_slice hq fun m i hi => ?_).symm
  rw [two_apply]
  fin_cases i
  · rw [show m 0 = D.T q from hi,h₁]
    rfl
  · rw [show m 1 = D.T q from hi,h₂]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The radius of a cap with the aperture `c_*` is in the range of the angular increments. -/
theorem IndividualCaps.δ_mem {C : IndividualChoices p} (κ : IndividualCaps C) {S K : ℝ}
    {G : TransportCap.Transport S K} (b : TransportCap.Cap G) (hb : b.c = κ.caps.c) :
    b.δ ∈ Ioc 0 C.cF := by
  refine ⟨b.δ_pos,?_⟩
  have h₁ : b.δ ≤ b.c := by
    refine div_le_self b.pos.le ?_
    rw [Real.one_le_sqrt]
    exact b.one_le
  exact h₁.trans (hb ▸ (κ.radius.trans ((min_le_left _ _).trans (min_le_right _ _))))

namespace Base.IsSigned

section Fields
variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C μ ε}
    {Λ : ℝ} {h : UniformDatum X.T Λ} {L : LabelCharts h} {K : ℝ} {hK : 1 ≤ K} {κ : CapConstants}
    {s : ∀ j, CapSystem κ j} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η} (hZ : X.IsSigned L hK s σ Z)
include hZ

section Point
variable {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ ν : Sphere)
include hq

/-- The normals are those of `u_-`. -/
theorem normal_eq : Z.transport.N q θ = PhaseSlab.normal X.phase q θ :=
  congrArg Prod.snd (hZ.same.N hq θ)

/-- The coefficient `d` is the one of `u_-`. -/
theorem d_eq : Z.transport.d q θ = (X.phase.jet q θ).d :=
  congrArg (·.d) (hZ.same.jet hq θ)

/-- The length of `χ` in the spatial slots is the ordinary length for `u_-`. -/
theorem chi_length : Z.transport.size q (Z.transport.chi q θ) =
    coefficientLength X.phase θ 3 q :=
  ((Z.charted.size_chi hq θ).symm.trans (Z.charted.ordinary_chi hq θ).symm).trans
    (hZ.length_eq hq θ .chi)

/-- The length of the increment of `χ` in the spatial slots is its observer length for `u_-`. -/
theorem chi_jump : Z.transport.size q (Z.transport.chi q θ - Z.transport.chi q ν) =
    PhaseSlab.size X.T.slab q (two ((X.phase.jet q θ).chi - (X.phase.jet q ν).chi)) := by
  have h₁ := Buffer.chi_time hq Z.phase θ
  have h₂ := Buffer.chi_time hq Z.phase ν
  have h₃ : Z.transport.size q (Z.transport.chi q θ - Z.transport.chi q ν) =
      TransportCap.tensorLength Z.datum.slab q
        (TransportCap.spatial ((Z.phase.jet q θ).chi - (Z.phase.jet q ν).chi)) :=
    congrArg (TransportCap.tensorLength Z.datum.slab q) (TransportCap.spatial_sub _ _).symm
  have h₄ := spatial_observer (D := Z.datum.slab) (q := q)
    (F := (Z.phase.jet q θ).chi - (Z.phase.jet q ν).chi) hq
    (by rw [_root_.sub_apply,h₁.1,h₂.1,sub_zero])
    fun Y => by rw [_root_.sub_apply,_root_.sub_apply,h₁.2,h₂.2,sub_zero]
  rw [h₃,h₄,hZ.same.slab.size hq,hZ.same.jet hq,hZ.same.jet hq]

end Point

/-- The curves of the transported charts are the rays of the faces of `u_-`. -/
theorem ray (θ : Sphere) (z : ℝ × Plane) :
    IsRay X.T minus θ (-z.1) fun t => (Z.charts.chart θ).x t z where
  initial := by
    have h₀ : (0:ℝ) ∈ Icc 0 X.S := zero_time X.T
    have h₁ : Z.phase.phase θ (0,(Z.charts.chart θ).x 0 z) = z.1 :=
      (Z.charts.chart θ).level 0 h₀ z
    have h₂ : Z.phase.phase θ (0,(Z.charts.chart θ).x 0 z) =
        X.T.u minus (0,(Z.charts.chart θ).x 0 z,θ) :=
      (hZ.same.phase 0 h₀ _ θ).trans
        (X.frame_fields (q := (0,(Z.charts.chart θ).x 0 z)) h₀ θ).1.1
    have h₃ := (X.frame_fields (q := (0,(Z.charts.chart θ).x 0 z)) h₀ θ).1.2
    rw [h₃,← h₂,h₁]
  velocity t ht := by
    refine ((Z.charts.chart θ).ray z t ht).congr_deriv ?_
    have hq : ((t,(Z.charts.chart θ).x t z) : Event).1 ∈ Icc 0 X.S := ht
    have h₁ : Z.datum.slab.n (t,(Z.charts.chart θ).x t z) =
        X.T.slab.n (t,(Z.charts.chart θ).x t z) := hZ.same.slab.lapse _ hq
    have h₂ := (Z.transport.direction_eq hq θ).trans
      ((hZ.normal_eq hq θ).trans (X.normal_eq hq θ))
    exact congrArg₂ (· • ·) h₁ h₂

/-- A bound of the norm in `L²(dt)` on every ray of the angle bounds the norm Q of the chart. -/
theorem chart_le {f g : Event → ℝ} {N : ℝ≥0∞} (θ : Sphere)
    (hf : ∀ q : Event, q.1 ∈ Icc 0 X.S → f q = g q)
    (hg : ∀ (v : ℝ) (γ : ℝ → Space), IsRay X.T minus θ v γ →
      eLpNorm (fun t => g (t,γ t)) 2 (volume.restrict (Icc 0 X.S)) ≤ N) :
    (Z.charts.chart θ).Q f ≤ N := by
  rw [TransportCap.SliceChart.Q,TransportCap.mixed,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le N (.of_forall fun z => ?_)
  refine (enorm_eq_self _).le.trans (le_trans (eLpNorm_congr_ae ?_).le (hg _ _ (hZ.ray θ z)))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hf _ ht

end Fields

section Rows
variable {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}
    {K H : ℝ} {hK : 1 ≤ K} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η}
    (hZ : X.IsSigned D.labels.toLabelCharts hK κ.system σ Z)
include hZ

/-- A bound on every face of `u_-` bounds the own norm of a cap. -/
theorem own_cap (b : TransportCap.Cap Z.transport) {f g : Event → Sphere → ℝ} {q : ℝ≥0∞}
    {N : ℝ≥0∞} (hf : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, f q θ = g q θ)
    (hg : ∀ θ ∈ b.cap, ∀ v, eLpNorm (fun q => g q θ) q (PhaseSlab.face X.phase v θ) ≤ N) :
    b.own q f ≤ N := by
  refine TransportCap.own_le Metric.isClosed_closedBall.measurableSet fun θ hθ v => ?_
  have h₁ : Z.transport.family.face v θ = Z.faceMeasure v θ :=
    TransportCap.face_phase Z.phase (mem_univ θ) v
  rw [h₁]
  exact (hZ.norm_eq (fun q hq => hf q hq θ) q v θ).le.trans (hg θ hθ v)

/-- **Row (1) of the transport data.** It holds on every cap of the aperture `c_*` over a signed
prefix with any chart constant `K ≥ 2H + 2C_σ`. -/
theorem firstOrder (R : PrefixRows H X D) (T : Recorded X D κ)
    (hH : 2 * H + 2 * C.tests.sym ≤ K) (h₀ : 0 ≤ H) (b : TransportCap.Cap Z.transport)
    (hb : b.c = κ.caps.c) : b.FirstOrder X.record.q.η := by
  have hη : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  have hs := C.tests.sym_pos.le
  have hw {x : ℝ} (hx : x ≤ K) : x * X.record.q.η ≤ K * X.record.q.η :=
    mul_le_mul_of_nonneg_right hx hη
  have hown (i : Fin 9) : ∀ θ ∈ b.cap, ∀ v,
      eLpNorm (fun q => coefficientLength X.phase θ i q) 2 (PhaseSlab.face X.phase v θ) ≤
        ENNReal.ofReal (K * X.record.q.η) := fun θ _ v =>
    (ownNorm_le_iff.mp (R.own i 2 le_rfl (by norm_num)) θ (mem_univ θ) v).trans
      (ENNReal.ofReal_le_ofReal (hw (by linarith)))
  have hr := κ.δ_mem b hb
  have hcap {θ : Sphere} (hθ : θ ∈ b.cap) : ‖(θ : Space) - b.ν‖ ≤ b.δ := b.mem_cap.mp hθ
  have hray (i : Fin 4) (v : ℝ) (γ : ℝ → Space) (hγ : IsRay X.T minus b.ν v γ) :
      eLpNorm (fun t => rayLengths X.T minus b.ν i (t,γ t)) 2 (volume.restrict (Icc 0 X.S)) ≤
        ENNReal.ofReal (H * X.record.q.η) :=
    (Finset.single_le_sum (f := fun i => eLpNorm (fun t => rayLengths X.T minus b.ν i (t,γ t)) 2
      (volume.restrict (Icc 0 X.S))) (fun _ _ => bot_le) (Finset.mem_univ i)).trans (R.rays hγ)
  refine ⟨Z.near,?_,?_,fun q hq θ _ => ?_,?_,fun q hq θ => ?_,?_⟩
  · exact hZ.own_cap b (fun q hq θ => hZ.chi_length hq θ) (hown 3)
  · refine le_trans (le_of_eq ?_) (hZ.own_cap b (f := fun q θ => |Z.transport.d q θ|)
      (fun q hq θ => congrArg abs (hZ.d_eq hq θ)) (hown 4))
    refine essSup_congr_ae (.of_forall fun z => ?_)
    exact (eLpNorm_norm _).symm
  · have h₁ := R.scalars q hq θ
    have h₂ := abs_nonneg (X.defect q θ)
    have h₃ : Z.transport.tau q θ = PhaseSlab.tau X.phase q θ := (hZ.symbols hq θ).2.1
    rw [h₃]
    exact (by linarith : _ ≤ H * X.record.q.η).trans (hw (by linarith))
  · have h₁ : b.Q (fun q => Z.transport.size q (Z.transport.chi q b.ν)) ≤
        ENNReal.ofReal (H * X.record.q.η) :=
      hZ.chart_le b.ν (fun q hq => hZ.chi_length hq b.ν) fun v γ hγ => hray 0 v γ hγ
    have h₂ : b.Q (fun q => Z.transport.d q b.ν) ≤ ENNReal.ofReal (H * X.record.q.η) := by
      refine hZ.chart_le b.ν (fun q hq => hZ.d_eq hq b.ν) fun v γ hγ => ?_
      refine le_trans (le_of_eq ?_) (hray 1 v γ hγ)
      rw [← eLpNorm_norm]
      exact congrArg (eLpNorm · 2 _) (funext fun t => (size_scalar _).symm)
    refine (add_le_add h₁ h₂).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg h₀ hη) (mul_nonneg h₀ hη)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hw (show 2 * H ≤ K by linarith)))
    ring
  · have h₁ : Z.transport.b q = X.phase.b q := funext fun ν => (hZ.symbols hq ν).1
    rw [h₁]
    exact (R.slope q hq θ).trans (hw (by linarith))
  · have hδ := b.δ_pos.le
    have h₁ : b.own 2 (fun q θ => Z.transport.size q (Z.transport.chi q θ -
        Z.transport.chi q b.ν)) ≤ ENNReal.ofReal (C.tests.sym * X.record.q.η * b.δ) :=
      hZ.own_cap b (fun q hq θ => hZ.chi_jump hq θ b.ν) fun θ hθ v =>
        T.symbols.chi b.ν θ b.δ hr (hcap hθ) v
    have h₂ : b.own 2 (fun q θ => Z.transport.d q θ - Z.transport.d q b.ν) ≤
        ENNReal.ofReal (C.tests.sym * X.record.q.η * b.δ) :=
      hZ.own_cap b (g := fun q θ => (X.phase.jet q θ).d - (X.phase.jet q b.ν).d)
        (fun q hq θ => congrArg₂ (· - ·) (hZ.d_eq hq θ) (hZ.d_eq hq b.ν)) fun θ hθ v =>
          T.symbols.d b.ν θ b.δ hr (hcap hθ) v
    refine (add_le_add h₁ h₂).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have h₃ := mul_le_mul_of_nonneg_right (hw (show 2 * C.tests.sym ≤ K by linarith)) hδ
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans h₃)
    ring

end Rows

end Base.IsSigned
end Curvature.Aggregation.PrefixData
