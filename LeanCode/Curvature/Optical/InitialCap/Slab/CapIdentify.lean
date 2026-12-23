import Curvature.Optical.Buffer.ExteriorFields
import Curvature.Optical.Buffer.ExteriorInput
import Curvature.Optical.InitialCap.Slab.BranchCap
import Curvature.Optical.InitialCap.Slab.CapRows
import Curvature.Optical.InitialCap.Slab.CommonCap
import Curvature.Optical.InitialCap.Slab.SameInput
import Curvature.Optical.MassiveShear.Closed

/-!
# The common cap and its graphs as one physical cap

For Definition `st:fm115-2:assembly-input`. The buffer of the common cap is an evolution of its cap
datum in the sense of Theorem `st:a16-optical-cap:traces`, for the increasing phase `u_-` only. At
angle `ω` put `ω₀ = ω` for `U_- = -u_-` and `ω₀ = -ω` for `U_+ = u_+`. Then
`U_σ(t,x,ω) = -u_-(t,x,ω₀)`, so all optical fields of a graph are those of `-U_σ` at `ω₀`. At time
zero the level `z` of the graph is the section `{U₀(·,ω₀) = -z}` with the same labels.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere Space)
open Annulus (Parameters)
open StripSelection (Frame)
open RicciCoordinates (field)
open Buffer (PreparedBuffer coefMatrix form_eq)
open BoundaryOptics (Input SameInput slab spatial grad)
open NormalData (plus minus signs)
open Bootstrap (Branch CapFields)
open Heat (Profiles)
open Sharp (X)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The angle `ω₀` of the seed for the graph of sign σ at the angle ω. -/
def seedAngle (σ : NormalData.Sign) (w : Sphere) : Sphere := if σ.val = 1 then -w else w

@[simp] theorem seedAngle_plus (w : Sphere) : seedAngle plus w = -w := if_pos rfl

@[simp] theorem seedAngle_minus (w : Sphere) : seedAngle minus w = w := if_neg (by norm_num [minus])

theorem seedAngle_val (σ : NormalData.Sign) (w : Sphere) :
    (seedAngle σ w).val = w.val ∨ (seedAngle σ w).val = -w.val := by
  rcases signs σ with rfl | rfl
  · exact Or.inr (by rw [seedAngle_plus]; rfl)
  · exact Or.inl (by rw [seedAngle_minus])

namespace CommonCap

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {P : CommonChoices p} {S h η : ℝ} (D : CommonCap P S h η)

local notation "U₀" => P.seed.U D.buffer.cap D.buffer.cap_size Frame.standard

/-! ## The evolution of the cap -/

/-- The signed optical datum of `-u_-` in one direction. -/
def datum (w : Sphere) : ClosedData 0 S Space Space :=
  D.buffer.phase.closed (mem_univ w) D.time.1 rfl D.buffer.vacuum D.buffer.maximal

theorem datum_full (w : Sphere) : ClosedData.cylinder 0 S Space ⊆ (D.datum w).Ω :=
  fun _ _ => mem_univ _

theorem slice_zero (x : Space) : D.buffer.slab.slice (0,x) = field D.buffer.cap.h x := by
  rw [← form_eq (D.buffer.slab.slice (0,x)),D.buffer.metric₀]
  rfl

theorem second_zero (x : Space) : D.buffer.slab.k (0,x) = field D.buffer.cap.l x := by
  rw [← form_eq (D.buffer.slab.k (0,x)),D.buffer.second₀]
  rfl

theorem datum_phase (w : Sphere) : ((D.datum w).capInput (D.datum_full w)).u =
    fun q => D.buffer.u (q.1,q.2,w) := funext fun _ => neg_neg _

/-- The buffer slab with its increasing phase is a vacuum evolution of the cap datum. -/
def evolution : Evolution D.buffer.cap U₀ S where
  pos := D.time.1
  a := D.buffer.slab.onTimes (AngularGeometry.NormalSlab.times_eq rfl)
  vacuum := by
    obtain ⟨w⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    exact (D.datum w).interior.vacuum
  positive z hz := D.buffer.slab.positive z.1 hz.1 z.2
  metric t ht := D.buffer.slab.riemannian t ht
  smooth_n := D.buffer.lapse_smooth
  smooth_h := D.buffer.slice_smooth
  u := D.buffer.u
  smooth_u := D.buffer.u_smooth
  eikonal z hz w := by
    have h := ((D.datum w).capInput (D.datum_full w)).eikonal z hz
    rw [D.datum_phase w] at h
    exact h
  initial := D.slice_zero
  second w x := (Input.k_slab _ D.buffer.slab rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (ClosedData.mem D.zero_mem)).trans (D.second_zero x)
  decay := D.lapse_decay
  equation := D.lapse_equation
  seed x w := D.buffer.seed₀ x w

/-- The physical slice of the cap with the initial lapse of the buffer. -/
def initial : Slice :=
  slice P.seed D.buffer.cap D.buffer.cap_size Frame.standard D.initial_lapse.smooth
    D.initial_lapse.positive

theorem initial_u : D.initial.u = U₀ := rfl

/-- The seed has no critical point, in every direction. -/
theorem seed_regular (w : Sphere) (x : Space) : Dx U₀ w x ≠ 0 := by
  have hz : ((0,x) : ℝ × Space) ∈ slab S := ClosedData.mem D.zero_mem
  have hr := (D.datum w).capInput_regular (D.datum_full w) hz
  have h := VacuumPhase.differential (Y := D.evolution.toVacuumPhase) (C := D.initial) w x
    D.evolution.seed
  rw [Input.regular,D.datum_phase w] at hr
  exact fun h₀ => hr (h.trans h₀)

/-- The fields of the evolution at time zero, from the connection of the slab, are the spatial
fields of the slice. -/
theorem evolution_fields : D.evolution.fields = D.initial.arrays :=
  VacuumPhase.arrays_eq (C := D.initial) D.evolution.initial D.evolution.seed D.seed_regular
    D.evolution.second fun _ => rfl

/-! ## The graphs on the whole product -/

/-- For both signs `U_σ(t,x,ω) = -u_-(t,x,ω₀)`. -/
theorem signed_identity (σ : NormalData.Sign) (w : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S)
    (x : Space) : (D.graph.branch σ w).d.U (t,x) = -D.buffer.u (t,x,seedAngle σ w) := by
  rcases signs σ with rfl | rfl
  · rw [seedAngle_plus]
    exact (D.signed_phases w ht x).1
  · rw [seedAngle_minus]
    exact (D.graph.signed w ht x).1

/-- The input `-U_σ` of a graph has the values of the evolution at `ω₀` on the closed slab. -/
theorem same (σ : NormalData.Sign) (w : Sphere) :
    SameInput ((D.graph.branch σ w).d.capInput (D.graph.branch σ w).full)
      (D.evolution.input (seedAngle σ w)) where
  lapse z hz := D.graph.lapse σ w z.1 hz.1 z.2
  metric z hz := congrFun (D.graph.metric σ w z.1 hz.1) z.2
  phase z hz := by
    change -(D.graph.branch σ w).d.U (z.1,z.2) = D.buffer.u (z.1,z.2,seedAngle σ w)
    rw [D.signed_identity σ w hz.1 z.2,neg_neg]

/-- The null lapse, the normal `b∇U_σ = -b∇u_-(·,ω₀)`, L, B, the screen projection, χ, its trace and
`Bτ-ντ` of a graph are those of `u_-` at `ω₀`, at every point of the closed slab. -/
theorem same_fields (σ : NormalData.Sign) (w : Sphere) {z : ℝ × Space} (hz : z ∈ slab S) :
    let I := (D.graph.branch σ w).d.capInput (D.graph.branch σ w).full
    let J := D.evolution.input (seedAngle σ w)
    ((D.graph.branch σ w).d.b z = J.b z ∧ (D.graph.branch σ w).d.spaceNormal z = J.N z ∧
      I.b z = J.b z ∧ I.N z = J.N z) ∧ (I.L z = J.L z ∧ I.B z = J.B z) ∧
    I.proj z = J.proj z ∧ I.k z = J.k z ∧ I.chi z = J.chi z ∧ I.tau z = J.tau z ∧
    (I.defect z = J.defect z ∧ I.nu z = J.nu z) ∧ I.mass z = J.mass z := by
  have H := D.same σ w
  have hf := (D.graph.branch σ w).full
  exact ⟨⟨((D.graph.branch σ w).d.capInput_b hf hz).symm.trans (H.b hz),
    ((D.graph.branch σ w).d.capInput_N hf hz).symm.trans (H.N hz),H.b hz,H.N hz⟩,
    ⟨H.L hz,H.B hz⟩,H.proj hz,H.k hz,H.chi hz,H.tau hz,⟨H.lapses.1 hz,H.lapses.2 hz⟩,H.mass hz⟩

/-! ## The graphs at time zero -/

theorem start (σ : NormalData.Sign) (w : Sphere) :
    BranchStart (D.graph.branch σ w) D.initial (seedAngle σ w) where
  metric x := (congrFun (D.graph.metric σ w 0 D.zero_mem) x).trans (D.slice_zero x)
  second x := ((D.same σ w).k (ClosedData.mem D.zero_mem)).trans (D.evolution.second _ x)
  lapse x := D.graph.lapse σ w 0 D.zero_mem x
  phase x := by
    rw [D.signed_identity σ w D.zero_mem x,D.buffer.seed₀]
    rfl

/-- The angular cap estimates at the actual size, for the seed and its reflection. -/
theorem angular_traces :
    AngularTraces D.initial (lapseCost P.seed) (defectCost P.seed) D.capSizeValue ∧
      AngularTraces D.initial.reflect (lapseCost P.seed) (defectCost P.seed) D.capSizeValue :=
  (angular_witness P.seed).2.2.2 D.buffer.cap D.buffer.cap_size Frame.standard
    D.initial_lapse.smooth D.initial_lapse.positive (D.capSize.trans (min_le_left _ _))

/-- Every level of the seed is a graph over any ordered orthonormal basis of the plane. -/
theorem seed_level (w : Sphere) (v : ℝ) (Q : RicciCoordinates.Mat 3) (hQ : Qᵀ * Q = 1)
    (hw : euclideanOperator Q (Sobolev.axis 2) = w.val) :
    ∃ T : Section D.initial.u w v, T.Q = Q := by
  obtain ⟨T⟩ := D.angular_traces.1.level w v
  exact T.rebase hQ hw

/-- The level z of a graph at time zero is the section `{U₀(·,ω₀) = -z}` over the axes of the graph,
with the same labels, the same induced metric, density and initial frame `γ₀^{-1/2}∂_y`, and with
the physical fields of the cap as its cap fields. -/
theorem level (σ : NormalData.Sign) (w : Sphere) (z : ℝ) :
    ∃ T : Section U₀ (seedAngle σ w) (-z),
      (∀ i, T.e i = (D.graph.branch σ w).axes.a i) ∧
      (∀ y, T.X y = (D.graph.branch σ w).x (0,z,y)) ∧
      (∀ y, ((D.graph.branch σ w).P₀ z).matrix y = T.gamma D.buffer.cap.h y) ∧
      (∀ y, Bootstrap.Root.matrix ((D.graph.branch σ w).P₀ z) y = T.E D.buffer.cap.h y) ∧
      (D.graph.branch σ w).cap z = T.capFields D.initial.arrays := by
  obtain ⟨T,he,hT⟩ := (D.start σ w).exists_section (seedAngle_val σ w) (D.seed_level _) z
  have hm := (D.start σ w).plane T hT
  exact ⟨T,he,hT,hm,T.root_matrix hm,(D.start σ w).cap T hT⟩

/-- The labels of a graph at time zero are unique, for every section over the same axes. -/
theorem level_unique (σ : NormalData.Sign) (w : Sphere) {z : ℝ}
    (T : Section U₀ (seedAngle σ w) (-z)) (he : ∀ i, T.e i = (D.graph.branch σ w).axes.a i)
    (y : X) : T.X y = (D.graph.branch σ w).x (0,z,y) ∧
      (D.graph.branch σ w).cap z = T.capFields D.initial.arrays := by
  have h := (D.start σ w).section_eq (seedAngle_val σ w) T he
  exact ⟨h y,(D.start σ w).cap T h⟩

/-- The three cap rows of every graph, at the size and with the constant of the physical cap
estimates. -/
theorem rows {q : Profiles} {K a : ℝ} (hE : Expansion D.initial.arrays U₀ q K a)
    (σ : NormalData.Sign) (w : Sphere) (z : ℝ) :
    CapFields.Rows ((D.graph.branch σ w).P₀ z) ((D.graph.branch σ w).cap z) q K a := by
  obtain ⟨T,-,-,hm,-,hc⟩ := D.level σ w z
  rw [hc]
  exact hE.cap_rows T _ hm

end CommonCap
end Curvature.Optical.InitialCap
