import Curvature.Optical.Alignment.Dispersive.Lapse
import Curvature.Optical.Alignment.Dispersive.Pointwise
import Curvature.ProductSlab.Slices
import Curvature.Strategy.Provisional.JointPhase

/-!
# The phase family of an alignment datum

The slab part of Lemma `st:fd115-3:dispersive`. The normalized phase `v_σ = σu_σ` is a phase family
on the closed product with its two time faces. Its null lapse and unit normal are the fields `b` and
`N` of the datum, and its slice vectors are the spatial vectors of the product. Hence pointwise
bounds for b, one isometry at every point and the optical charts give the conditions (D1)-(D5) and
the alignment on every interval of times.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Real RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Coarea (vectorLength)
open Dispersive (Aligned Target angularD angularLength)
open Dispersive.Rays (TransportedDatum)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open PhaseSlab.SliceTangent (form)
open Strategy.Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₀" => Optical.NormalizedPhase.Interval.model

variable {K Λ S η : ℝ}

/-- A vector of the slice as a tangent vector of the closed product. -/
def spatialVector {J : Time.Domain} (q : J × Space) : Space →L[ℝ] TangentSpace A₀ q :=
  ((incl_invertible q).choose.symm : Event →L[ℝ] TangentSpace A₀ q).comp
    (ContinuousLinearMap.inr ℝ ℝ Space)

theorem spatialVector_incl {J : Time.Domain} (q : J × Space) (u : Space) :
    dι q (spatialVector q u) = (0,u) :=
  (DFunLike.congr_fun (incl_invertible q).choose_spec.symm _).trans
    ((incl_invertible q).choose.apply_symm_apply _)

theorem eq_spatialVector {J : Time.Domain} {q : J × Space} {X : TangentSpace A₀ q} {u : Space}
    (h : dι q X = (0,u)) : X = spatialVector q u :=
  (incl_invertible q).injective (h.trans (spatialVector_incl q u).symm)

namespace Background
variable (B : Background Λ S) (σ : Sign)

/-- The normalized phase `v_σ = σu_σ` is a phase family on the closed product. -/
theorem family : Dispersive.PhaseFamily (V := Space) A₀ B.toFramed.field B.toFramed.times
    (cutClock B.toFramed.times) (fun _ => Space) slice
      B.toFramed.slabMetric.temporal.orientation (fun w => σ.val * B.phases.joint σ w) :=
  (B.phases.strichartz σ).family (PhasePair.time_slab B.toFramed)

section Point
variable (q : B.toFramed.times × Space) (θ : Sphere)

theorem family_b : (B.family σ).b q = B.datum.b σ (incl q) := funext fun θ =>
  ((B.phases.strichartz σ).family_fields (PhasePair.time_slab B.toFramed) q θ).1.trans
    (B.phases.strichartz_b σ B.time B.vacuum B.maximal q θ)

theorem family_N : (B.family σ).N q θ = spatialVector q (B.datum.V σ (incl q) θ) := by
  refine eq_spatialVector ?_
  have h := ((B.phases.strichartz σ).family_fields (PhasePair.time_slab B.toFramed) q θ).2.1
  refine (congrArg (dι q) h).trans ((map_smul _ _ _).trans ?_)
  refine (congrArg (σ.val • ·) (B.phases.strichartz_N σ B.time B.vacuum B.maximal q θ)).trans ?_
  refine Prod.ext (smul_zero _) ?_
  change σ.val • σ.val • _ = _
  rw [smul_smul,TransportedDatum.sign_sq,one_smul]
  rfl

theorem family_dN (v : planeAt θ) : (B.family σ).dN q θ v =
    spatialVector q (angularD (B.datum.V σ (incl q)) θ v) := by
  have hV := (normal_angle B.datum σ (p := incl q) q.1.property θ).mdifferentiableAt (by simp)
  let R : Space →L[ℝ] Event := spatialVector q
  have hN : ((B.family σ).N q : Sphere → Event) = R ∘ B.datum.V σ (incl q) :=
    funext fun ν => B.family_N σ q ν
  refine (congrArg (fun f : Sphere → Event => angularD f θ v) hN).trans ?_
  exact (Dispersive.angularD_comp R.differentiableAt hV v).trans (by rw [R.fderiv]; rfl)

theorem field_spatial (u w : Space) : B.toFramed.field q (spatialVector q u) (spatialVector q w) =
    B.datum.slab.slice (incl q) u w := by
  refine (congrArg₂ (fun x y => B.metric (incl q) x y) (spatialVector_incl q u)
    (spatialVector_incl q w)).trans ((Lapse.Fields.metric_apply B.toFields _ _ _).trans ?_)
  change -(B.n (incl q))^2 * 0 * 0 + B.g (incl q) u w = B.g (incl q) u w
  rw [mul_zero,zero_add]

theorem length_spatial (u : Space) : vectorLength B.toFramed.field (spatialVector q u) =
    vectorLength (B.sliceMetric q.1.val) (p := q.2) u :=
  congrArg Real.sqrt (B.field_spatial q u u)

/-- The error of an isometry in the closed product is the error on the slice. -/
theorem family_error (Q : Space →L[ℝ] Space) :
    vectorLength B.toFramed.field ((B.family σ).N q θ - (spatialVector q).comp Q θ.val) +
      angularLength B.toFramed.field
        ((B.family σ).dN q θ - ((spatialVector q).comp Q).comp (planeAt θ).subtypeL) =
      alignmentError (B.sliceMetric q.1.val) q.2 (B.datum.V σ (incl q)) Q θ := by
  refine congrArg₂ (· + ·) ?_ (congrArg iSup (funext fun v => ?_))
  · rw [B.family_N,ContinuousLinearMap.comp_apply,← map_sub]
    exact B.length_spatial q _
  · refine Eq.trans ?_ (B.length_spatial q (angularD (B.datum.V σ (incl q)) θ v - Q v.val.val))
    refine congrArg (vectorLength B.toFramed.field) ?_
    rw [map_sub]
    exact congrArg (· - _) (B.family_dN σ q θ v)

end Point

/-- The optical maps of `v_σ` are global charts when the angular labels are. -/
theorem family_charts (L : LabelCharts B.uniform) (r : B.toFramed.times) (θ : Sphere) :
    ∃ e : Space ≃ₘ^∞⟮𝓘(ℝ,Space),𝓘(ℝ,Target θ)⟯ Target θ, ⇑e = (B.family σ).Φ r θ := by
  refine ⟨(L.angular σ θ r.val).symm.trans
    (planeLabels (L.round σ θ)).toDiffeomorph,funext fun x => ?_⟩
  change planeLabels (L.round σ θ) ((L.angular σ θ r.val).symm x) =
    opticalMap (P := fun _ => Space) slice (fun w => σ.val * B.phases.joint σ w) r θ x
  rw [L.angular_symm σ θ r.val r.property,opticalMap_smul slice σ.val r θ
    ((B.phases.strichartz σ).angle_differentiable _ θ),
    B.phases.optical_labels σ B.time B.vacuum B.maximal r (L.round σ θ) x,smul_smul,
    TransportedDatum.sign_sq,one_smul]
  rfl

/-- The conditions (D1)-(D5) and the alignment on an interval of times, from the pointwise bounds
of the null lapse, one isometry at every point and the angular labels. -/
theorem family_conditions (L : LabelCharts B.uniform) {I : Set ℝ} (hI : I.OrdConnected)
    (hS : I ⊆ Icc 0 S) {ε δ : ℝ} (hδ : 0 < δ) (hε : ε ≤ 1/20) (hc : 3*δ ≤ ε)
    (hb : ∀ t ∈ I, ∀ (x : Space) (θ : Sphere),
      |B.datum.b σ (t,x) θ - 1| + ‖angularD (B.datum.b σ (t,x)) θ‖ ≤ ε)
    (hQ : ∀ t ∈ I, ∀ x : Space, ∃ Q : Space →L[ℝ] Space,
      (∀ u w, B.datum.slab.slice (t,x) (Q u) (Q w) = ⟪u,w⟫) ∧
        ∀ θ, alignmentError (B.sliceMetric t) x (B.datum.V σ (t,x)) Q θ ≤ δ) :
    (B.family σ).Hypotheses I ε ∧ Aligned (B.family σ) I δ := by
  have hπ : π/2*δ ≤ ε := by nlinarith [Real.pi_lt_four]
  have hq : 2*δ+δ^2 ≤ ε := by nlinarith
  refine ⟨⟨hI,hS,by linarith,hε,fun q hq' => ?_,fun q hq' θ => ?_,fun q hq' θ v w => ?_,
    fun q hq' θ ν => ?_,fun r _ θ => B.family_charts σ L r θ⟩,
      ⟨hI,hS,hδ,by linarith,fun q hq' => ?_⟩⟩
  · change Curvature.lapse A₀ B.toFramed.field (cutClock B.toFramed.times) q ∈ _
    rw [B.toFramed.slabMetric.lapse_eq]
    have h := B.lapse _ (incl_mem_slab q)
    exact ⟨h.1,h.2.trans one_le_two⟩
  · have h := hb q.1.val hq' q.2 θ
    rw [Dispersive.PhaseFamily.D2At,Dispersive.PhaseFamily.db,B.family_b σ q]
    exact h
  · obtain ⟨Q,h₁,h₂⟩ := hQ q.1.val hq' q.2
    have h := gram_error (g := B.sliceMetric q.1.val) (x := q.2) h₁ h₂ hδ.le θ v w
    have he : (B.family σ).Gram q θ v w = form (B.sliceMetric q.1.val) q.2
        (angularD (B.datum.V σ (incl q)) θ v) (angularD (B.datum.V σ (incl q)) θ w) := by
      rw [Dispersive.PhaseFamily.Gram,B.family_dN,B.family_dN]
      exact B.field_spatial q _ _
    rw [he]
    exact h.trans (by gcongr)
  · obtain ⟨Q,h₁,h₂⟩ := hQ q.1.val hq' q.2
    have hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 (B.datum.V σ (incl q)) := fun ν =>
      (normal_angle B.datum σ (p := incl q) q.1.property ν).of_le (by simp)
    have h := chord_error (g := B.sliceMetric q.1.val) (x := q.2) h₁ h₂ hN hδ.le θ ν
    have he : vectorLength B.toFramed.field ((B.family σ).N q θ - (B.family σ).N q ν) =
        vectorLength (B.sliceMetric q.1.val) (p := q.2)
          (B.datum.V σ (incl q) θ - B.datum.V σ (incl q) ν) := by
      rw [B.family_N,B.family_N,← map_sub]
      exact B.length_spatial q _
    rw [he]
    exact ⟨le_trans (by gcongr) h.1,h.2.trans (by gcongr)⟩
  · obtain ⟨Q,h₁,h₂⟩ := hQ q.1.val hq' q.2
    refine ⟨(spatialVector q).comp Q,fun x => ?_,fun x y => ?_,fun θ => ?_⟩
    · refine (ProductSlab.clock_deriv q _).trans ?_
      exact congrArg Prod.fst (spatialVector_incl q (Q x))
    · exact (B.field_spatial q _ _).trans (h₁ x y)
    · exact (B.family_error σ q θ Q).trans_le (h₂ θ)

end Background
end Curvature.Optical.Alignment
